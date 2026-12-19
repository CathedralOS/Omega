// Lowers 128-bit fixed-width integers (`i128` and `u128`) onto Alpha's 64-bit
// signed-only ALU using frame-backed two-word `(lo, hi)` little-endian slots.

use legalized_operations::{
    LegalizedExactIntegerOperator as Operator, LegalizedSaturatingOperator as SaturatingOperator,
    LegalizedScalarComparison as Comparison,
};
use semantic_vocabulary::{ClosedScalarType, IntegerSign, IntegerType, IntegerValue};

use super::integer::BitwiseOp;
use super::{
    AUXILIARY, FIRST_STAGING, Fixed, Instruction, RIGHT_SCRATCH, Register, SCRATCH, STRIDE,
    Selector, TEMP1, TEMP2, TEMP5, TEMP6, TEMP7, Value, ValueId,
};

// High staging registers (outside the register allocator's R16..R127 bank)
// used as intra-instruction temporaries for 128-bit arithmetic.
const W0: Register = Fixed(FIRST_STAGING);
const W1: Register = Fixed(FIRST_STAGING + 1);
const W2: Register = Fixed(FIRST_STAGING + 2);
const W3: Register = Fixed(FIRST_STAGING + 3);
const W4: Register = Fixed(FIRST_STAGING + 4);
const W5: Register = Fixed(FIRST_STAGING + 5);
const W6: Register = Fixed(FIRST_STAGING + 6);
const W7: Register = Fixed(FIRST_STAGING + 7);
const W8: Register = Fixed(FIRST_STAGING + 8);
const W9: Register = Fixed(FIRST_STAGING + 9);
const W10: Register = Fixed(FIRST_STAGING + 10);
const W11: Register = Fixed(FIRST_STAGING + 11);

impl Selector<'_> {
    pub(super) fn is_wide_value(&self, value: ValueId) -> bool {
        self.wide_values
            .binary_search_by_key(&value, |&(id, _)| id)
            .is_ok()
    }

    pub(super) fn wide_value_slot(&self, value: ValueId) -> Result<usize, String> {
        self.wide_values
            .binary_search_by_key(&value, |&(id, _)| id)
            .map(|pos| self.wide_values[pos].1)
            .map_err(|_| format!("missing Alpha 128-bit frame slot for {value:?}"))
    }

    pub(super) fn load_wide_pair(
        &mut self,
        value: ValueId,
        lo: Register,
        hi: Register,
    ) -> Result<(), String> {
        let slot = self.wide_value_slot(value)?;
        self.code.extend([
            Instruction::LocalAddress(slot),
            Instruction::Load(lo, SCRATCH),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(hi, SCRATCH),
        ]);
        Ok(())
    }

    pub(super) fn store_wide_pair(
        &mut self,
        destination: ValueId,
        lo: Register,
        hi: Register,
    ) -> Result<(), String> {
        let slot = self.wide_value_slot(destination)?;
        self.code.extend([
            Instruction::LocalAddress(slot),
            Instruction::Store(SCRATCH, lo),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, hi),
        ]);
        Ok(())
    }

    // Loads any integer `ValueId` (1..=64 or 128 bits) as a 128-bit `(lo, hi)` pair.
    fn load_as_wide_pair(
        &mut self,
        value: ValueId,
        signed: bool,
        lo: Register,
        hi: Register,
    ) -> Result<(), String> {
        if self.is_wide_value(value) {
            self.load_wide_pair(value, lo, hi)
        } else {
            self.code.push(Instruction::Mov(lo, Value(value)));
            self.emit_extend_u64_to_wide_hi(lo, hi, signed);
            Ok(())
        }
    }

    // Computes the upper 64 bits for extending `lo` to 128 bits.
    fn emit_extend_u64_to_wide_hi(&mut self, lo: Register, hi: Register, signed: bool) {
        if !signed {
            self.code.push(Instruction::Imm(hi, 0));
            return;
        }
        let is_neg = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, 0),
            Instruction::JumpLess(lo, SCRATCH, is_neg),
            Instruction::Imm(hi, 0),
            Instruction::Jump(done),
            Instruction::Label(is_neg),
            Instruction::Imm(hi, u64::MAX),
            Instruction::Label(done),
        ]);
    }

    // Jumps to `target` if `left < right` in unsigned 64-bit order.
    // Clobbers `SCRATCH` and `RIGHT_SCRATCH`.
    fn emit_jump_u64_less(&mut self, left: Register, right: Register, target: super::Label) {
        self.code.extend([
            Instruction::Imm(SCRATCH, 1u64 << 63),
            Instruction::Imm(RIGHT_SCRATCH, 1u64 << 63),
            Instruction::Add(SCRATCH, left),
            Instruction::Add(RIGHT_SCRATCH, right),
            Instruction::JumpLess(SCRATCH, RIGHT_SCRATCH, target),
        ]);
    }

    // Sets `dst` to 1 if `src` has bit 63 set (`src < 0` signed), else 0.
    // Clobbers `SCRATCH`.
    fn emit_high_bit(&mut self, dst: Register, src: Register) {
        let is_neg = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, 0),
            Instruction::JumpLess(src, SCRATCH, is_neg),
            Instruction::Imm(dst, 0),
            Instruction::Jump(done),
            Instruction::Label(is_neg),
            Instruction::Imm(dst, 1),
            Instruction::Label(done),
        ]);
    }

    // Negates `(lo, hi)` in place (128-bit two's complement).
    // Clobbers `SCRATCH`, `RIGHT_SCRATCH`.
    fn emit_negate_wide(&mut self, lo: Register, hi: Register) {
        let no_borrow = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, 0),
            Instruction::Sub(SCRATCH, lo),
            Instruction::Mov(lo, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 0),
            Instruction::Sub(RIGHT_SCRATCH, hi),
            Instruction::Mov(hi, RIGHT_SCRATCH),
            Instruction::JumpZero(lo, no_borrow),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(hi, SCRATCH),
            Instruction::Label(no_borrow),
        ]);
    }

    // Splits unsigned 64-bit `input` into `lo32` (`input & 0xffff_ffff`) and
    // `hi32` (`input >>u 32`), both in `[0, 2^32 - 1]`.
    // Clobbers `SCRATCH`, `RIGHT_SCRATCH`, `AUXILIARY`.
    fn emit_split_u64_32(&mut self, input: Register, lo32: Register, hi32: Register) {
        let is_neg = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Mov(SCRATCH, input),
            Instruction::Imm(AUXILIARY, 0),
            Instruction::JumpLess(SCRATCH, AUXILIARY, is_neg),
            // Non-negative path: `SCRATCH` in `[0, 2^63 - 1]`.
            Instruction::Imm(RIGHT_SCRATCH, 1u64 << 32),
            Instruction::Mov(hi32, SCRATCH),
            Instruction::Div(hi32, RIGHT_SCRATCH),
            Instruction::Mov(lo32, SCRATCH),
            Instruction::Mod(lo32, RIGHT_SCRATCH),
            Instruction::Jump(done),
            // Negative path (`input >= 2^63`): clear bit 63, split, add 2^31 to hi32.
            Instruction::Label(is_neg),
            Instruction::Imm(AUXILIARY, 1u64 << 63),
            Instruction::Sub(SCRATCH, AUXILIARY),
            Instruction::Imm(RIGHT_SCRATCH, 1u64 << 32),
            Instruction::Mov(hi32, SCRATCH),
            Instruction::Div(hi32, RIGHT_SCRATCH),
            Instruction::Imm(AUXILIARY, 1u64 << 31),
            Instruction::Add(hi32, AUXILIARY),
            Instruction::Mov(lo32, SCRATCH),
            Instruction::Mod(lo32, RIGHT_SCRATCH),
            Instruction::Label(done),
        ]);
    }

    // Computes `(a * b) >>u 64` into `dst` (unsigned 64x64 -> high 64 bits).
    // Inputs `a`, `b` must not alias `SCRATCH`/`RIGHT_SCRATCH`/`AUXILIARY`/`TEMP1`/`W4..W11`.
    fn emit_mul_hi_u64(&mut self, dst: Register, a: Register, b: Register) {
        // Split a -> (W4=a_lo, W5=a_hi), b -> (W6=b_lo, W7=b_hi).
        self.emit_split_u64_32(a, W4, W5);
        self.emit_split_u64_32(b, W6, W7);
        // p0 = a_lo * b_lo -> W8, split -> p0_hi in W9 (discard lo).
        self.code
            .extend([Instruction::Mov(W8, W4), Instruction::Mul(W8, W6)]);
        self.emit_split_u64_32(W8, TEMP1, W9);
        // p1 = a_lo * b_hi -> W8, split -> (TEMP1=p1_lo, W10=p1_hi).
        self.code
            .extend([Instruction::Mov(W8, W4), Instruction::Mul(W8, W7)]);
        self.emit_split_u64_32(W8, TEMP1, W10);
        // mid = p0_hi + p1_lo -> W9.
        self.code.push(Instruction::Add(W9, TEMP1));
        // p2 = a_hi * b_lo -> W8, split -> (TEMP1=p2_lo, W11=p2_hi).
        self.code
            .extend([Instruction::Mov(W8, W5), Instruction::Mul(W8, W6)]);
        self.emit_split_u64_32(W8, TEMP1, W11);
        // mid += p2_lo; mid_carry = mid / 2^32 (mid < 3 * 2^32 < 2^63).
        self.code.extend([
            Instruction::Add(W9, TEMP1),
            Instruction::Imm(RIGHT_SCRATCH, 1u64 << 32),
            Instruction::Div(W9, RIGHT_SCRATCH),
            // p3 = a_hi * b_hi -> dst; dst += p1_hi + p2_hi + mid_carry.
            Instruction::Mov(dst, W5),
            Instruction::Mul(dst, W7),
            Instruction::Add(dst, W10),
            Instruction::Add(dst, W11),
            Instruction::Add(dst, W9),
        ]);
    }

    // Unsigned 128-bit restoring binary division:
    // Inputs: dividend `(W0=lo, W1=hi)`, divisor `(W2=lo, W3=hi)`.
    // Outputs: quotient `(W0=lo, W1=hi)`, remainder `(W4=lo, W5=hi)`.
    // Traps on division by zero.
    fn emit_div_rem_u128(&mut self) {
        let check_hi = self.label();
        let trap_zero = self.label();
        let nonzero = self.label();
        let loop_head = self.label();
        let check_r_ge_d = self.label();
        let hi_eq = self.label();
        let do_sub = self.label();
        let set_borrow = self.label();
        let no_borrow = self.label();
        let skip_sub = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::JumpZero(W2, check_hi),
            Instruction::Jump(nonzero),
            Instruction::Label(check_hi),
            Instruction::JumpZero(W3, trap_zero),
            Instruction::Jump(nonzero),
            Instruction::Label(trap_zero),
            Instruction::Trap,
            Instruction::Label(nonzero),
            // R = 0, count = 128.
            Instruction::Imm(W4, 0),
            Instruction::Imm(W5, 0),
            Instruction::Imm(W6, 128),
            Instruction::Label(loop_head),
            Instruction::JumpZero(W6, done),
        ]);
        // Save MSBs: W7 = msb(N_HI), W8 = msb(N_LO), W9 = msb(R_HI), W10 = msb(R_LO).
        self.emit_high_bit(W7, W1);
        self.emit_high_bit(W8, W0);
        self.emit_high_bit(W9, W5);
        self.emit_high_bit(W10, W4);
        self.code.extend([
            // Shift N left by 1.
            Instruction::Add(W0, W0),
            Instruction::Add(W1, W1),
            Instruction::Add(W1, W8),
            // Shift R left by 1 and bring in msb(N_HI).
            Instruction::Add(W4, W4),
            Instruction::Add(W4, W7),
            Instruction::Add(W5, W5),
            Instruction::Add(W5, W10),
            // If r_carry (W9) != 0, R >= 2^128 > D, so always subtract.
            Instruction::JumpZero(W9, check_r_ge_d),
            Instruction::Jump(do_sub),
            Instruction::Label(check_r_ge_d),
        ]);
        // Compare R vs D unsigned: if R_HI <u D_HI -> skip_sub; if R_HI != D_HI -> do_sub;
        // if R_LO <u D_LO -> skip_sub; else do_sub.
        self.emit_jump_u64_less(W5, W3, skip_sub);
        self.code.extend([
            Instruction::JumpEqual(W5, W3, hi_eq),
            Instruction::Jump(do_sub),
            Instruction::Label(hi_eq),
        ]);
        self.emit_jump_u64_less(W4, W2, skip_sub);
        self.code.extend([
            Instruction::Label(do_sub),
            // Subtract D from R: borrow = (R_LO <u D_LO) ? 1 : 0.
            Instruction::Imm(W11, 0),
        ]);
        self.emit_jump_u64_less(W4, W2, set_borrow);
        self.code.extend([
            Instruction::Jump(no_borrow),
            Instruction::Label(set_borrow),
            Instruction::Imm(W11, 1),
            Instruction::Label(no_borrow),
            Instruction::Sub(W4, W2),
            Instruction::Sub(W5, W3),
            Instruction::Sub(W5, W11),
            // Set bit 0 of quotient.
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(W0, SCRATCH),
            Instruction::Label(skip_sub),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(W6, SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn wide_constant(
        &mut self,
        destination: ValueId,
        value: IntegerValue,
    ) -> Result<(), String> {
        let bits = match value {
            IntegerValue::Signed(v) => v as u128,
            IntegerValue::Unsigned(v) => v,
        };
        let lo = bits as u64;
        let hi = (bits >> 64) as u64;
        self.code
            .extend([Instruction::Imm(TEMP1, lo), Instruction::Imm(TEMP2, hi)]);
        self.store_wide_pair(destination, TEMP1, TEMP2)
    }

    pub(super) fn wide_cast_or_widen(
        &mut self,
        destination: ValueId,
        operand: ValueId,
    ) -> Result<(), String> {
        let dst_wide = self.is_wide_value(destination);
        let src_wide = self.is_wide_value(operand);
        match (src_wide, dst_wide) {
            (true, true) => {
                self.load_wide_pair(operand, TEMP1, TEMP2)?;
                self.store_wide_pair(destination, TEMP1, TEMP2)
            }
            (false, true) => {
                let src_signed = self
                    .value_types
                    .binary_search_by_key(&operand, |&(id, _)| id)
                    .ok()
                    .map(|idx| self.value_types[idx].1)
                    .is_some_and(|ty| {
                        matches!(
                            ty,
                            ClosedScalarType::Integer(int) if int.sign() == IntegerSign::Signed
                        )
                    });
                self.code.push(Instruction::Mov(TEMP1, Value(operand)));
                self.emit_extend_u64_to_wide_hi(TEMP1, TEMP2, src_signed);
                self.store_wide_pair(destination, TEMP1, TEMP2)
            }
            (true, false) => {
                let slot = self.wide_value_slot(operand)?;
                self.code.extend([
                    Instruction::LocalAddress(slot),
                    Instruction::Load(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
            (false, false) => {
                self.code
                    .push(Instruction::Mov(Value(destination), Value(operand)));
                Ok(())
            }
        }
    }

    pub(super) fn wide_compare(
        &mut self,
        predicate: Comparison,
        types: [ClosedScalarType; 2],
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let [
            ClosedScalarType::Integer(left_type),
            ClosedScalarType::Integer(right_type),
        ] = types
        else {
            return Err("Alpha 128-bit comparison requires integer operands".into());
        };
        let left_signed = left_type.as_checking().sign() == IntegerSign::Signed;
        let right_signed = right_type.as_checking().sign() == IntegerSign::Signed;

        // Load left into (W0=lo, W1=hi) and right into (W2=lo, W3=hi).
        self.load_as_wide_pair(left, left_signed, W0, W1)?;
        self.load_as_wide_pair(right, right_signed, W2, W3)?;

        let done = self.label();
        if predicate == Comparison::Equal {
            let not_eq = self.label();
            if left_signed != right_signed {
                // If the signed operand is negative, it can never equal an unsigned operand.
                let signed_hi = if left_signed { W1 } else { W3 };
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpLess(signed_hi, SCRATCH, not_eq),
                ]);
            }
            let hi_eq = self.label();
            self.code.extend([
                Instruction::JumpEqual(W1, W3, hi_eq),
                Instruction::Jump(not_eq),
                Instruction::Label(hi_eq),
                Instruction::Imm(AUXILIARY, 1),
                Instruction::JumpEqual(W0, W2, done),
                Instruction::Label(not_eq),
                Instruction::Imm(AUXILIARY, 0),
                Instruction::Label(done),
                Instruction::Mov(Value(result), AUXILIARY),
            ]);
            return Ok(());
        }

        // Less or LessOrEqual: `a <= b` is `!(b < a)`.
        let invert = predicate == Comparison::LessOrEqual;
        let (a_lo, a_hi, a_signed, b_lo, b_hi, b_signed) = if invert {
            (W2, W3, right_signed, W0, W1, left_signed)
        } else {
            (W0, W1, left_signed, W2, W3, right_signed)
        };
        let is_less = self.label();
        let not_less = self.label();

        if a_signed != b_signed {
            if a_signed {
                // a is signed, b is unsigned: if a < 0 then a < b is true.
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpLess(a_hi, SCRATCH, is_less),
                ]);
            } else {
                // a is unsigned, b is signed: if b < 0 then a < b is false.
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpLess(b_hi, SCRATCH, not_less),
                ]);
            }
            // Both non-negative: unsigned compare.
            self.emit_jump_u64_less(a_hi, b_hi, is_less);
        } else if a_signed {
            self.code.push(Instruction::JumpLess(a_hi, b_hi, is_less));
        } else {
            self.emit_jump_u64_less(a_hi, b_hi, is_less);
        }

        let hi_eq = self.label();
        self.code.extend([
            Instruction::JumpEqual(a_hi, b_hi, hi_eq),
            Instruction::Jump(not_less),
            Instruction::Label(hi_eq),
        ]);
        self.emit_jump_u64_less(a_lo, b_lo, is_less);
        self.code.extend([
            Instruction::Label(not_less),
            Instruction::Imm(AUXILIARY, u64::from(invert)),
            Instruction::Jump(done),
            Instruction::Label(is_less),
            Instruction::Imm(AUXILIARY, u64::from(!invert)),
            Instruction::Label(done),
            Instruction::Mov(Value(result), AUXILIARY),
        ]);
        Ok(())
    }

    pub(super) fn wide_arithmetic(
        &mut self,
        operator: Operator,
        integer: IntegerType,
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let signed = integer.sign() == IntegerSign::Signed;
        self.load_wide_pair(left, W0, W1)?;
        self.load_wide_pair(right, W2, W3)?;
        match operator {
            Operator::Add => {
                let add_carry = self.label();
                let no_carry = self.label();
                self.code.extend([
                    Instruction::Mov(W4, W0),
                    Instruction::Add(W4, W2),
                    Instruction::Mov(W5, W1),
                    Instruction::Add(W5, W3),
                ]);
                // Carry iff W4 <u W0.
                self.emit_jump_u64_less(W4, W0, add_carry);
                self.code.extend([
                    Instruction::Jump(no_carry),
                    Instruction::Label(add_carry),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(W5, SCRATCH),
                    Instruction::Label(no_carry),
                ]);
                self.store_wide_pair(result, W4, W5)
            }
            Operator::Subtract => {
                let sub_borrow = self.label();
                let no_borrow = self.label();
                self.code.extend([
                    Instruction::Mov(W4, W0),
                    Instruction::Sub(W4, W2),
                    Instruction::Mov(W5, W1),
                    Instruction::Sub(W5, W3),
                ]);
                // Borrow iff W0 <u W2.
                self.emit_jump_u64_less(W0, W2, sub_borrow);
                self.code.extend([
                    Instruction::Jump(no_borrow),
                    Instruction::Label(sub_borrow),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Sub(W5, SCRATCH),
                    Instruction::Label(no_borrow),
                ]);
                self.store_wide_pair(result, W4, W5)
            }
            Operator::Multiply => {
                // res_lo = W0 * W2; res_hi = mul_hi_u64(W0, W2) + W0 * W3 + W1 * W2.
                self.emit_mul_hi_u64(TEMP6, W0, W2);
                self.code.extend([
                    Instruction::Mov(TEMP7, W0),
                    Instruction::Mul(TEMP7, W3),
                    Instruction::Add(TEMP6, TEMP7),
                    Instruction::Mov(TEMP7, W1),
                    Instruction::Mul(TEMP7, W2),
                    Instruction::Add(TEMP6, TEMP7),
                    Instruction::Mov(TEMP5, W0),
                    Instruction::Mul(TEMP5, W2),
                ]);
                self.store_wide_pair(result, TEMP5, TEMP6)
            }
            Operator::Divide | Operator::Remainder => {
                let is_rem = operator == Operator::Remainder;
                if !signed {
                    self.emit_div_rem_u128();
                    if is_rem {
                        self.store_wide_pair(result, W4, W5)
                    } else {
                        self.store_wide_pair(result, W0, W1)
                    }
                } else {
                    // Record sign bits in TEMP6 (n_neg) and TEMP7 (d_neg).
                    let n_done = self.label();
                    let d_done = self.label();
                    self.emit_high_bit(TEMP6, W1);
                    self.code.push(Instruction::JumpZero(TEMP6, n_done));
                    self.emit_negate_wide(W0, W1);
                    self.code.push(Instruction::Label(n_done));

                    self.emit_high_bit(TEMP7, W3);
                    self.code.push(Instruction::JumpZero(TEMP7, d_done));
                    self.emit_negate_wide(W2, W3);
                    self.code.push(Instruction::Label(d_done));

                    self.emit_div_rem_u128();

                    let res_done = self.label();
                    if is_rem {
                        self.code.push(Instruction::JumpZero(TEMP6, res_done));
                        self.emit_negate_wide(W4, W5);
                        self.code.push(Instruction::Label(res_done));
                        self.store_wide_pair(result, W4, W5)
                    } else {
                        self.code
                            .push(Instruction::JumpEqual(TEMP6, TEMP7, res_done));
                        self.emit_negate_wide(W0, W1);
                        self.code.push(Instruction::Label(res_done));
                        self.store_wide_pair(result, W0, W1)
                    }
                }
            }
        }
    }

    pub(super) fn wide_bitwise_not(
        &mut self,
        result: ValueId,
        operand: ValueId,
    ) -> Result<(), String> {
        self.load_wide_pair(operand, TEMP1, TEMP2)?;
        self.code.extend([
            Instruction::Imm(SCRATCH, u64::MAX),
            Instruction::Sub(SCRATCH, TEMP1),
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Imm(SCRATCH, u64::MAX),
            Instruction::Sub(SCRATCH, TEMP2),
            Instruction::Mov(TEMP2, SCRATCH),
        ]);
        self.store_wide_pair(result, TEMP1, TEMP2)
    }

    pub(super) fn wide_bitwise(
        &mut self,
        op: BitwiseOp,
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        self.load_wide_pair(left, W0, W1)?;
        self.load_wide_pair(right, W2, W3)?;
        self.bitwise_regs(op, W4, W0, W2);
        self.bitwise_regs(op, W5, W1, W3);
        self.store_wide_pair(result, W4, W5)
    }

    pub(super) fn wide_shift(
        &mut self,
        right: bool,
        wrapping: bool,
        integer: IntegerType,
        count_signed: bool,
        result: ValueId,
        value: ValueId,
        count: ValueId,
    ) -> Result<(), String> {
        let signed = integer.sign() == IntegerSign::Signed;
        self.load_wide_pair(value, W0, W1)?;
        // Extract shift count into W2.
        if self.is_wide_value(count) {
            let slot = self.wide_value_slot(count)?;
            self.code.extend([
                Instruction::LocalAddress(slot),
                Instruction::Load(W2, SCRATCH),
            ]);
        } else {
            self.code.push(Instruction::Mov(W2, Value(count)));
        }
        if wrapping {
            // Reduce count modulo 128 into [0, 127].
            if count_signed {
                let neg_mod = self.label();
                let done_mod = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, 128),
                    Instruction::Mod(W2, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 0),
                    Instruction::JumpLess(W2, RIGHT_SCRATCH, neg_mod),
                    Instruction::Jump(done_mod),
                    Instruction::Label(neg_mod),
                    Instruction::Add(W2, SCRATCH),
                    Instruction::Label(done_mod),
                ]);
            } else {
                // Unsigned count: handle bit 63 set by stripping 2^63 (which is 0 mod 128).
                let high_set = self.label();
                let nonneg = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpLess(W2, SCRATCH, high_set),
                    Instruction::Jump(nonneg),
                    Instruction::Label(high_set),
                    Instruction::Imm(SCRATCH, 1u64 << 63),
                    Instruction::Sub(W2, SCRATCH),
                    Instruction::Label(nonneg),
                    Instruction::Imm(SCRATCH, 128),
                    Instruction::Mod(W2, SCRATCH),
                ]);
            }
        }

        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Label(loop_head),
            Instruction::JumpZero(W2, done),
        ]);
        if !right {
            // Shift left by 1: carry = msb(lo), lo = lo + lo, hi = hi + hi + carry.
            self.emit_high_bit(W3, W0);
            self.code.extend([
                Instruction::Add(W0, W0),
                Instruction::Add(W1, W1),
                Instruction::Add(W1, W3),
            ]);
        } else {
            // Shift right by 1:
            // bit0_hi = W1 & 1; lo = (lo >>u 1) | (bit0_hi << 63); hi = hi >>(s/u) 1.
            self.emit_shift_right_1_u64(W0);
            // Extract bit 0 of W1 into W3 (handles negative W1 too: W1 % 2 is -1, 0, or 1).
            let bit_zero = self.label();
            self.code.extend([
                Instruction::Mov(W3, W1),
                Instruction::Imm(SCRATCH, 2),
                Instruction::Mod(W3, SCRATCH),
                Instruction::JumpZero(W3, bit_zero),
                Instruction::Imm(SCRATCH, 1u64 << 63),
                Instruction::Add(W0, SCRATCH),
                Instruction::Label(bit_zero),
            ]);
            if signed {
                self.emit_shift_right_1_i64(W1);
            } else {
                self.emit_shift_right_1_u64(W1);
            }
        }
        self.code.extend([
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(W2, SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        self.store_wide_pair(result, W0, W1)
    }

    // Unsigned right shift by 1 on a 64-bit register `reg` in place.
    // Clobbers `SCRATCH`, `RIGHT_SCRATCH`.
    fn emit_shift_right_1_u64(&mut self, reg: Register) {
        let neg = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, 0),
            Instruction::JumpLess(reg, SCRATCH, neg),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Div(reg, RIGHT_SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(neg),
            Instruction::Imm(SCRATCH, 1u64 << 63),
            Instruction::Sub(reg, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Div(reg, RIGHT_SCRATCH),
            Instruction::Imm(SCRATCH, 1u64 << 62),
            Instruction::Add(reg, SCRATCH),
            Instruction::Label(done),
        ]);
    }

    // Arithmetic (signed) right shift by 1 on a 64-bit register `reg` in place.
    // Clobbers `SCRATCH`, `RIGHT_SCRATCH`.
    fn emit_shift_right_1_i64(&mut self, reg: Register) {
        let neg = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, 0),
            Instruction::JumpLess(reg, SCRATCH, neg),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Div(reg, RIGHT_SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(neg),
            // Floor division by 2 for negative `reg`:
            // clear bit 63 -> divide by 2 -> add 2^62 + 2^63 (= 0xc000_0000_0000_0000).
            Instruction::Imm(SCRATCH, 1u64 << 63),
            Instruction::Sub(reg, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Div(reg, RIGHT_SCRATCH),
            Instruction::Imm(SCRATCH, 0xc000_0000_0000_0000),
            Instruction::Add(reg, SCRATCH),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn wide_saturating_binary(
        &mut self,
        operator: SaturatingOperator,
        integer: IntegerType,
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let signed = integer.sign() == IntegerSign::Signed;
        self.load_wide_pair(left, W0, W1)?;
        self.load_wide_pair(right, W2, W3)?;
        match (operator, signed) {
            (SaturatingOperator::Add, false) => {
                let has_carry = self.label();
                let no_carry = self.label();
                let overflow = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(W4, W0),
                    Instruction::Add(W4, W2),
                    Instruction::Mov(W5, W1),
                    Instruction::Add(W5, W3),
                ]);
                // Check hi overflow from W1 + W3: overflow if W5 <u W1.
                self.emit_jump_u64_less(W5, W1, overflow);
                // Check lo carry: carry if W4 <u W0.
                self.emit_jump_u64_less(W4, W0, has_carry);
                self.code.extend([
                    Instruction::Jump(no_carry),
                    Instruction::Label(has_carry),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(W5, SCRATCH),
                    Instruction::JumpZero(W5, overflow),
                    Instruction::Label(no_carry),
                    Instruction::Jump(done),
                    Instruction::Label(overflow),
                    Instruction::Imm(W4, u64::MAX),
                    Instruction::Imm(W5, u64::MAX),
                    Instruction::Label(done),
                ]);
                self.store_wide_pair(result, W4, W5)
            }
            (SaturatingOperator::Subtract, false) => {
                let underflow = self.label();
                let hi_eq = self.label();
                let do_sub = self.label();
                let has_borrow = self.label();
                let no_borrow = self.label();
                let done = self.label();
                // Underflow iff left <u right.
                self.emit_jump_u64_less(W1, W3, underflow);
                self.code.extend([
                    Instruction::JumpEqual(W1, W3, hi_eq),
                    Instruction::Jump(do_sub),
                    Instruction::Label(hi_eq),
                ]);
                self.emit_jump_u64_less(W0, W2, underflow);
                self.code.extend([
                    Instruction::Label(do_sub),
                    Instruction::Mov(W4, W0),
                    Instruction::Sub(W4, W2),
                    Instruction::Mov(W5, W1),
                    Instruction::Sub(W5, W3),
                ]);
                self.emit_jump_u64_less(W0, W2, has_borrow);
                self.code.extend([
                    Instruction::Jump(no_borrow),
                    Instruction::Label(has_borrow),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Sub(W5, SCRATCH),
                    Instruction::Label(no_borrow),
                    Instruction::Jump(done),
                    Instruction::Label(underflow),
                    Instruction::Imm(W4, 0),
                    Instruction::Imm(W5, 0),
                    Instruction::Label(done),
                ]);
                self.store_wide_pair(result, W4, W5)
            }
            _ => Err(format!(
                "unsupported Alpha 128-bit saturating binary {operator:?} on {integer:?}"
            )),
        }
    }

    pub(super) fn emit_wide_parallel_copy(
        &mut self,
        copies: &[(ValueId, ValueId)],
    ) -> Result<(), String> {
        if copies.len() * 2 > 256 - usize::from(FIRST_STAGING) {
            return Err("Alpha staging register bank exhausted for 128-bit edge copy".into());
        }
        for (index, &(_, source)) in copies.iter().enumerate() {
            let lo = Fixed(FIRST_STAGING + (index * 2) as u8);
            let hi = Fixed(FIRST_STAGING + (index * 2 + 1) as u8);
            self.load_wide_pair(source, lo, hi)?;
        }
        for (index, &(destination, _)) in copies.iter().enumerate() {
            let lo = Fixed(FIRST_STAGING + (index * 2) as u8);
            let hi = Fixed(FIRST_STAGING + (index * 2 + 1) as u8);
            self.store_wide_pair(destination, lo, hi)?;
        }
        Ok(())
    }
}
