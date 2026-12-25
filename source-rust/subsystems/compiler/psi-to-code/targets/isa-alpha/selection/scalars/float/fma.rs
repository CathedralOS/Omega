use semantic_vocabulary::IeeeFloatFormat;

use super::super::{
    AUXILIARY, Instruction, RIGHT_SCRATCH, Register, SCRATCH, Selector, TEMP1, TEMP2, TEMP3, TEMP4,
    TEMP5, TEMP6, TEMP7,
};
use super::{AlphaRounding, FMA_ABSC, FMA_CLO, FMA_EC, FMA_EP, FMA_PHI, FMA_PLO, FMA_SC, FMA_SP};

impl Selector<'_> {
    // Exact IEEE 754-2019 single-rounding fused multiply-add `round(a * b + c)`
    // across `binary32` (exact 51-bit accumulator) and `binary64` (exact
    // 110-bit 2-limb base-2^55 accumulator) and all four rounding directions.
    pub(super) fn emit_fma(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        addend: Register,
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
        self.emit_split_ieee_float(addend, format, FMA_SC, FMA_ABSC, None);

        let sp_zero = self.label();
        let got_sp = self.label();
        let return_nan = self.label();
        let a_inf = self.label();
        let b_inf = self.label();
        let prod_is_inf = self.label();
        let prod_and_c_inf = self.label();
        let return_prod_inf = self.label();
        let return_c_inf = self.label();
        let prod_zero = self.label();
        let both_zero = self.label();
        let return_cancel_zero = self.label();
        let done = self.label();

        self.code.extend([
            // Product sign `FMA_SP = s_a ^ s_b`.
            Instruction::JumpEqual(TEMP1, TEMP3, sp_zero),
            Instruction::Imm(FMA_SP, 1),
            Instruction::Jump(got_sp),
            Instruction::Label(sp_zero),
            Instruction::Imm(FMA_SP, 0),
            Instruction::Label(got_sp),
            // Special cases in exact IEEE 754-2019 order:
            // 1. Any NaN -> qNaN.
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, return_nan),
            Instruction::JumpLess(SCRATCH, TEMP4, return_nan),
            Instruction::JumpLess(SCRATCH, FMA_ABSC, return_nan),
            // 2. Inf in `a` or `b` (`Inf * 0 + c -> qNaN`, `Inf + (-Inf) -> qNaN`).
            Instruction::JumpEqual(TEMP2, SCRATCH, a_inf),
            Instruction::JumpEqual(TEMP4, SCRATCH, b_inf),
            // 3. Finite `a`, `b` with infinite `c` -> `c`.
            Instruction::JumpEqual(FMA_ABSC, SCRATCH, return_c_inf),
            // 4. Finite `a`, `b`, `c` with `a == 0` or `b == 0`.
            Instruction::JumpZero(TEMP2, prod_zero),
            Instruction::JumpZero(TEMP4, prod_zero),
        ]);

        // Unpack and normalize both finite non-zero factors.
        self.emit_unpack_normalized(TEMP2, format, FMA_EP, TEMP3);
        self.emit_unpack_normalized(TEMP4, format, TEMP6, TEMP4);
        self.code.extend([
            Instruction::Add(FMA_EP, TEMP6),
            Instruction::Imm(SCRATCH, bias),
            Instruction::Sub(FMA_EP, SCRATCH),
        ]);

        match format {
            IeeeFloatFormat::Binary32 => {
                // Exact 51-bit representation (`[2^50, 2^51 - 1]` = 48 exact bits + 3 GRS bits).
                let prod_no_carry = self.label();
                let prod_ready = self.label();
                let f32_pack = self.label();
                let check_mag = self.label();
                let do_swap = self.label();
                let ordered = self.label();
                let align_sticky = self.label();
                let sticky_only = self.label();
                let aligned = self.label();
                let do_add = self.label();
                let do_sub = self.label();
                let add_sticky = self.label();
                let pack_set_sticky = self.label();
                let pack_ready = self.label();

                self.code.extend([
                    Instruction::Mov(FMA_PHI, TEMP3),
                    Instruction::Mul(FMA_PHI, TEMP4),
                    Instruction::Imm(SCRATCH, 1u64 << 47),
                    Instruction::JumpLess(FMA_PHI, SCRATCH, prod_no_carry),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(FMA_EP, RIGHT_SCRATCH),
                    Instruction::Jump(prod_ready),
                    Instruction::Label(prod_no_carry),
                    Instruction::Add(FMA_PHI, FMA_PHI),
                    Instruction::Label(prod_ready),
                    Instruction::Imm(SCRATCH, 8),
                    Instruction::Mul(FMA_PHI, SCRATCH),
                    // If `c == 0`, skip addend and round exact product directly.
                    Instruction::JumpZero(FMA_ABSC, f32_pack),
                ]);
                self.emit_unpack_normalized(FMA_ABSC, format, FMA_EC, FMA_ABSC);
                self.code.extend([
                    Instruction::Imm(SCRATCH, 1u64 << 27),
                    Instruction::Mul(FMA_ABSC, SCRATCH),
                    // Order so `P = (FMA_SP, FMA_EP, FMA_PHI) >= C = (FMA_SC, FMA_EC, FMA_ABSC)`.
                    Instruction::JumpLess(FMA_EP, FMA_EC, do_swap),
                    Instruction::JumpEqual(FMA_EP, FMA_EC, check_mag),
                    Instruction::Jump(ordered),
                    Instruction::Label(check_mag),
                    Instruction::JumpLess(FMA_PHI, FMA_ABSC, do_swap),
                    Instruction::Jump(ordered),
                    Instruction::Label(do_swap),
                    Instruction::Mov(SCRATCH, FMA_SP),
                    Instruction::Mov(FMA_SP, FMA_SC),
                    Instruction::Mov(FMA_SC, SCRATCH),
                    Instruction::Mov(SCRATCH, FMA_EP),
                    Instruction::Mov(FMA_EP, FMA_EC),
                    Instruction::Mov(FMA_EC, SCRATCH),
                    Instruction::Mov(SCRATCH, FMA_PHI),
                    Instruction::Mov(FMA_PHI, FMA_ABSC),
                    Instruction::Mov(FMA_ABSC, SCRATCH),
                    Instruction::Label(ordered),
                    // Align `FMA_ABSC` right by `diff = FMA_EP - FMA_EC` (`TEMP6`) with sticky bit 0.
                    Instruction::Mov(TEMP6, FMA_EP),
                    Instruction::Sub(TEMP6, FMA_EC),
                    Instruction::JumpZero(TEMP6, aligned),
                    Instruction::Imm(SCRATCH, 50),
                    Instruction::JumpLess(SCRATCH, TEMP6, sticky_only),
                    Instruction::Imm(TEMP7, 1),
                ]);
                self.emit_pow2_scale(TEMP7, TEMP6, RIGHT_SCRATCH, 50);
                self.code.extend([
                    Instruction::Mov(SCRATCH, FMA_ABSC),
                    Instruction::Mod(SCRATCH, TEMP7),
                    Instruction::Div(FMA_ABSC, TEMP7),
                    Instruction::JumpZero(SCRATCH, aligned),
                    Instruction::Mov(SCRATCH, FMA_ABSC),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, align_sticky),
                    Instruction::Jump(aligned),
                    Instruction::Label(align_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(FMA_ABSC, SCRATCH),
                    Instruction::Jump(aligned),
                    Instruction::Label(sticky_only),
                    Instruction::Imm(FMA_ABSC, 1),
                    Instruction::Label(aligned),
                    // Combine `FMA_PHI` and `FMA_ABSC`.
                    Instruction::JumpEqual(FMA_SP, FMA_SC, do_add),
                    Instruction::Jump(do_sub),
                    Instruction::Label(do_add),
                    Instruction::Add(FMA_PHI, FMA_ABSC),
                    Instruction::Imm(SCRATCH, 1u64 << 51),
                    Instruction::JumpLess(FMA_PHI, SCRATCH, f32_pack),
                    Instruction::Mov(SCRATCH, FMA_PHI),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Div(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Imm(AUXILIARY, 1),
                    Instruction::Add(FMA_EP, AUXILIARY),
                    Instruction::JumpZero(SCRATCH, f32_pack),
                    Instruction::Mov(SCRATCH, FMA_PHI),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, add_sticky),
                    Instruction::Jump(f32_pack),
                    Instruction::Label(add_sticky),
                    Instruction::Add(FMA_PHI, AUXILIARY),
                    Instruction::Jump(f32_pack),
                    Instruction::Label(do_sub),
                    Instruction::Sub(FMA_PHI, FMA_ABSC),
                    Instruction::JumpZero(FMA_PHI, return_cancel_zero),
                ]);
                self.emit_normalize_up(FMA_PHI, FMA_EP, 1u64 << 50, None, RIGHT_SCRATCH);
                self.code.extend([
                    // Compress `[2^50, 2^51 - 1]` -> `TEMP2` in `[2^26, 2^27 - 1]` with sticky bit 0.
                    Instruction::Label(f32_pack),
                    Instruction::Imm(SCRATCH, 1u64 << 24),
                    Instruction::Mov(TEMP6, FMA_PHI),
                    Instruction::Mod(TEMP6, SCRATCH),
                    Instruction::Mov(TEMP2, FMA_PHI),
                    Instruction::Div(TEMP2, SCRATCH),
                    Instruction::JumpZero(TEMP6, pack_ready),
                    Instruction::Mov(SCRATCH, TEMP2),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, pack_set_sticky),
                    Instruction::Jump(pack_ready),
                    Instruction::Label(pack_set_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(TEMP2, SCRATCH),
                    Instruction::Label(pack_ready),
                    Instruction::Mov(TEMP1, FMA_SP),
                    Instruction::Mov(TEMP5, FMA_EP),
                ]);
            }
            IeeeFloatFormat::Binary64 => {
                // Exact 106-bit product via 26-bit split -> 2-limb base-2^55 accumulator
                // `(FMA_PHI in [2^53, 2^54 - 1], FMA_PLO in [0, 2^55 - 1])`.
                let base26 = 1u64 << 26;
                let base55 = 1u64 << 55;
                let prod_no_carry = self.label();
                let prod_ready = self.label();
                let f64_pack = self.label();
                let check_hi = self.label();
                let check_lo = self.label();
                let do_swap = self.label();
                let ordered = self.label();
                let sticky_only = self.label();
                let shift_small = self.label();
                let med_no_lo = self.label();
                let apply_sticky = self.label();
                let set_sticky = self.label();
                let aligned = self.label();
                let do_add = self.label();
                let add_no_lo_carry = self.label();
                let add_set_sticky = self.label();
                let do_sub = self.label();
                let sub_borrow = self.label();
                let sub_no_borrow = self.label();
                let sub_hi_zero = self.label();
                let sub_norm_loop = self.label();
                let sub_norm_step = self.label();
                let sub_norm_no_carry = self.label();
                let pack_set_sticky = self.label();
                let pack_ready = self.label();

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
                    // Combine `(p_hi, p_mid, p_lo)` into `(TEMP6 = hi, TEMP7 = lo)` base 2^52.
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
                    // Normalize `(TEMP6, TEMP7)` base 2^52 -> `(FMA_PHI, FMA_PLO)` base 2^55.
                    Instruction::Imm(SCRATCH, 1u64 << 53),
                    Instruction::JumpLess(TEMP6, SCRATCH, prod_no_carry),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(FMA_EP, RIGHT_SCRATCH),
                    Instruction::Mov(FMA_PHI, TEMP6),
                    Instruction::Mov(FMA_PLO, TEMP7),
                    Instruction::Imm(SCRATCH, 8),
                    Instruction::Mul(FMA_PLO, SCRATCH),
                    Instruction::Jump(prod_ready),
                    Instruction::Label(prod_no_carry),
                    Instruction::Mov(FMA_PHI, TEMP6),
                    Instruction::Add(FMA_PHI, FMA_PHI),
                    Instruction::Mov(FMA_PLO, TEMP7),
                    Instruction::Imm(SCRATCH, 16),
                    Instruction::Mul(FMA_PLO, SCRATCH),
                    Instruction::Imm(SCRATCH, base55),
                    Instruction::Mov(TEMP3, FMA_PLO),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Add(FMA_PHI, TEMP3),
                    Instruction::Mod(FMA_PLO, SCRATCH),
                    Instruction::Label(prod_ready),
                    // If `c == 0`, skip addend and round exact product directly.
                    Instruction::JumpZero(FMA_ABSC, f64_pack),
                ]);
                self.emit_unpack_normalized(FMA_ABSC, format, FMA_EC, FMA_ABSC);
                self.code.extend([
                    Instruction::Add(FMA_ABSC, FMA_ABSC), // C_hi in [2^53, 2^54 - 2]
                    Instruction::Imm(FMA_CLO, 0),
                    // Order so `A = (FMA_SP, FMA_EP, FMA_PHI, FMA_PLO) >= B = (FMA_SC, FMA_EC, FMA_ABSC, FMA_CLO)`.
                    Instruction::JumpLess(FMA_EP, FMA_EC, do_swap),
                    Instruction::JumpEqual(FMA_EP, FMA_EC, check_hi),
                    Instruction::Jump(ordered),
                    Instruction::Label(check_hi),
                    Instruction::JumpLess(FMA_PHI, FMA_ABSC, do_swap),
                    Instruction::JumpEqual(FMA_PHI, FMA_ABSC, check_lo),
                    Instruction::Jump(ordered),
                    Instruction::Label(check_lo),
                    Instruction::JumpLess(FMA_PLO, FMA_CLO, do_swap),
                    Instruction::Jump(ordered),
                    Instruction::Label(do_swap),
                    Instruction::Mov(SCRATCH, FMA_SP),
                    Instruction::Mov(FMA_SP, FMA_SC),
                    Instruction::Mov(FMA_SC, SCRATCH),
                    Instruction::Mov(SCRATCH, FMA_EP),
                    Instruction::Mov(FMA_EP, FMA_EC),
                    Instruction::Mov(FMA_EC, SCRATCH),
                    Instruction::Mov(SCRATCH, FMA_PHI),
                    Instruction::Mov(FMA_PHI, FMA_ABSC),
                    Instruction::Mov(FMA_ABSC, SCRATCH),
                    Instruction::Mov(SCRATCH, FMA_PLO),
                    Instruction::Mov(FMA_PLO, FMA_CLO),
                    Instruction::Mov(FMA_CLO, SCRATCH),
                    Instruction::Label(ordered),
                    // Align `B = (FMA_ABSC, FMA_CLO)` right by `diff = FMA_EP - FMA_EC` (`TEMP6`).
                    Instruction::Mov(TEMP6, FMA_EP),
                    Instruction::Sub(TEMP6, FMA_EC),
                    Instruction::JumpZero(TEMP6, aligned),
                    Instruction::Imm(SCRATCH, 108),
                    Instruction::JumpLess(SCRATCH, TEMP6, sticky_only),
                    Instruction::Imm(SCRATCH, 55),
                    Instruction::JumpLess(TEMP6, SCRATCH, shift_small),
                    // Medium shift (`55 <= diff <= 108`): `k = diff - 55`.
                    Instruction::Sub(TEMP6, SCRATCH),
                    Instruction::Imm(TEMP7, 1),
                ]);
                self.emit_pow2_scale(TEMP7, TEMP6, RIGHT_SCRATCH, 53);
                self.code.extend([
                    Instruction::Mov(SCRATCH, FMA_ABSC),
                    Instruction::Mod(SCRATCH, TEMP7),
                    Instruction::JumpZero(FMA_CLO, med_no_lo),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Label(med_no_lo),
                    Instruction::Mov(FMA_CLO, FMA_ABSC),
                    Instruction::Div(FMA_CLO, TEMP7),
                    Instruction::Imm(FMA_ABSC, 0),
                    Instruction::Jump(apply_sticky),
                    // Small shift (`1 <= diff <= 54`).
                    Instruction::Label(shift_small),
                    Instruction::Imm(TEMP7, 1),
                ]);
                self.emit_pow2_scale(TEMP7, TEMP6, RIGHT_SCRATCH, 54);
                self.code.extend([
                    Instruction::Imm(TEMP4, base55),
                    Instruction::Div(TEMP4, TEMP7), // 2^(55 - diff)
                    Instruction::Mov(SCRATCH, FMA_CLO),
                    Instruction::Mod(SCRATCH, TEMP7), // rem_lo -> sticky
                    Instruction::Div(FMA_CLO, TEMP7),
                    Instruction::Mov(TEMP3, FMA_ABSC),
                    Instruction::Mod(TEMP3, TEMP7),
                    Instruction::Mul(TEMP3, TEMP4), // carry_hi * 2^(55 - diff)
                    Instruction::Add(FMA_CLO, TEMP3),
                    Instruction::Div(FMA_ABSC, TEMP7),
                    Instruction::Label(apply_sticky),
                    Instruction::JumpZero(SCRATCH, aligned),
                    Instruction::Mov(TEMP3, FMA_CLO),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(TEMP3, RIGHT_SCRATCH),
                    Instruction::JumpZero(TEMP3, set_sticky),
                    Instruction::Jump(aligned),
                    Instruction::Label(set_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(FMA_CLO, SCRATCH),
                    Instruction::Jump(aligned),
                    Instruction::Label(sticky_only),
                    Instruction::Imm(FMA_ABSC, 0),
                    Instruction::Imm(FMA_CLO, 1),
                    Instruction::Label(aligned),
                    // Combine `A = (FMA_PHI, FMA_PLO)` and `B = (FMA_ABSC, FMA_CLO)`.
                    Instruction::JumpEqual(FMA_SP, FMA_SC, do_add),
                    Instruction::Jump(do_sub),
                    // Same sign: 2-limb add + optional 1-bit right-shift carry with sticky.
                    Instruction::Label(do_add),
                    Instruction::Add(FMA_PLO, FMA_CLO),
                    Instruction::Add(FMA_PHI, FMA_ABSC),
                    Instruction::Imm(SCRATCH, base55),
                    Instruction::JumpLess(FMA_PLO, SCRATCH, add_no_lo_carry),
                    Instruction::Sub(FMA_PLO, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Label(add_no_lo_carry),
                    Instruction::Imm(SCRATCH, 1u64 << 54),
                    Instruction::JumpLess(FMA_PHI, SCRATCH, f64_pack),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mov(TEMP3, FMA_PLO),
                    Instruction::Mod(TEMP3, RIGHT_SCRATCH),
                    Instruction::Div(FMA_PLO, RIGHT_SCRATCH),
                    Instruction::Mov(TEMP4, FMA_PHI),
                    Instruction::Mod(TEMP4, RIGHT_SCRATCH),
                    Instruction::Div(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Mul(TEMP4, SCRATCH), // hi_lsb * 2^54
                    Instruction::Add(FMA_PLO, TEMP4),
                    Instruction::Imm(AUXILIARY, 1),
                    Instruction::Add(FMA_EP, AUXILIARY),
                    Instruction::JumpZero(TEMP3, f64_pack),
                    Instruction::Mov(TEMP3, FMA_PLO),
                    Instruction::Mod(TEMP3, RIGHT_SCRATCH),
                    Instruction::JumpZero(TEMP3, add_set_sticky),
                    Instruction::Jump(f64_pack),
                    Instruction::Label(add_set_sticky),
                    Instruction::Add(FMA_PLO, AUXILIARY),
                    Instruction::Jump(f64_pack),
                    // Opposite sign: 2-limb sub + cancellation check + left-normalization.
                    Instruction::Label(do_sub),
                    Instruction::JumpLess(FMA_PLO, FMA_CLO, sub_borrow),
                    Instruction::Jump(sub_no_borrow),
                    Instruction::Label(sub_borrow),
                    Instruction::Imm(SCRATCH, base55),
                    Instruction::Add(FMA_PLO, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Label(sub_no_borrow),
                    Instruction::Sub(FMA_PLO, FMA_CLO),
                    Instruction::Sub(FMA_PHI, FMA_ABSC),
                    Instruction::JumpZero(FMA_PHI, sub_hi_zero),
                    Instruction::Jump(sub_norm_loop),
                    Instruction::Label(sub_hi_zero),
                    Instruction::JumpZero(FMA_PLO, return_cancel_zero),
                    // Fast 54-bit shift when top 55 bits cancelled completely.
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mov(FMA_PHI, FMA_PLO),
                    Instruction::Div(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Mod(FMA_PLO, RIGHT_SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 54),
                    Instruction::Mul(FMA_PLO, SCRATCH),
                    Instruction::Imm(SCRATCH, 54),
                    Instruction::Sub(FMA_EP, SCRATCH),
                    Instruction::Label(sub_norm_loop),
                    Instruction::Imm(SCRATCH, 1u64 << 53),
                    Instruction::JumpLess(FMA_PHI, SCRATCH, sub_norm_step),
                    Instruction::Jump(f64_pack),
                    Instruction::Label(sub_norm_step),
                    Instruction::Add(FMA_PHI, FMA_PHI),
                    Instruction::Add(FMA_PLO, FMA_PLO),
                    Instruction::Imm(SCRATCH, base55),
                    Instruction::JumpLess(FMA_PLO, SCRATCH, sub_norm_no_carry),
                    Instruction::Sub(FMA_PLO, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Label(sub_norm_no_carry),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(FMA_EP, RIGHT_SCRATCH),
                    Instruction::Jump(sub_norm_loop),
                    // Compress `(FMA_PHI, FMA_PLO)` -> `TEMP2` in `[2^55, 2^56 - 1]` with sticky bit 0.
                    Instruction::Label(f64_pack),
                    Instruction::Mov(TEMP2, FMA_PHI),
                    Instruction::Imm(SCRATCH, 4),
                    Instruction::Mul(TEMP2, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 53),
                    Instruction::Mov(TEMP3, FMA_PLO),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Add(TEMP2, TEMP3),
                    Instruction::Mov(TEMP6, FMA_PLO),
                    Instruction::Mod(TEMP6, SCRATCH),
                    Instruction::JumpZero(TEMP6, pack_ready),
                    Instruction::Mov(SCRATCH, TEMP2),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, pack_set_sticky),
                    Instruction::Jump(pack_ready),
                    Instruction::Label(pack_set_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(TEMP2, SCRATCH),
                    Instruction::Label(pack_ready),
                    Instruction::Mov(TEMP1, FMA_SP),
                    Instruction::Mov(TEMP5, FMA_EP),
                ]);
            }
        }

        self.emit_pack_rounded_float(destination, format, rounding);
        self.code.extend([
            Instruction::Jump(done),
            // Special exits.
            Instruction::Label(a_inf),
            Instruction::JumpZero(TEMP4, return_nan),
            Instruction::Jump(prod_is_inf),
            Instruction::Label(b_inf),
            Instruction::JumpZero(TEMP2, return_nan),
            Instruction::Label(prod_is_inf),
            Instruction::JumpEqual(FMA_ABSC, SCRATCH, prod_and_c_inf),
            Instruction::Jump(return_prod_inf),
            Instruction::Label(prod_and_c_inf),
            Instruction::JumpEqual(FMA_SP, FMA_SC, return_prod_inf),
            Instruction::Jump(return_nan),
            Instruction::Label(return_prod_inf),
            Instruction::Imm(destination, inf),
            Instruction::JumpZero(FMA_SP, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(return_c_inf),
            Instruction::Imm(destination, inf),
            Instruction::JumpZero(FMA_SC, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(prod_zero),
            Instruction::JumpZero(FMA_ABSC, both_zero),
            Instruction::Mov(destination, FMA_ABSC),
            Instruction::JumpZero(FMA_SC, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(both_zero),
            Instruction::Mov(TEMP1, FMA_SP),
            if rounding == AlphaRounding::TowardNegative {
                Instruction::Add(TEMP1, FMA_SC)
            } else {
                Instruction::Mul(TEMP1, FMA_SC)
            },
            Instruction::Imm(destination, 0),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(destination, sign_bit),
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
            Instruction::Jump(done),
            Instruction::Label(return_nan),
            Instruction::Imm(destination, qnan),
            Instruction::Label(done),
        ]);
    }
}
