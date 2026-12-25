// Lowers 128-bit fixed-width integers (`i128` and `u128`) onto Alpha's 64-bit
// signed-only ALU using frame-backed two-word `(lo, hi)` little-endian slots.

use legalized_operations::{
    LegalizedExactIntegerOperator as Operator, LegalizedSaturatingOperator as SaturatingOperator,
    LegalizedScalarComparison as Comparison,
};
use semantic_vocabulary::{ClosedScalarType, IntegerSign, IntegerType, IntegerValue};

use super::integer::BitwiseOp;
use super::{
    AUXILIARY, AlphaRuntimeHelper, FIRST_STAGING, Fixed, Instruction, RIGHT_SCRATCH, Register,
    SCRATCH, STRIDE, Selector, TEMP1, TEMP2, TEMP5, TEMP6, TEMP7, Value, ValueId,
};

// High staging registers (outside the register allocator's R16..R127 bank)
// used as intra-instruction temporaries for 128-bit arithmetic.
const W0: Register = Fixed(FIRST_STAGING);
const W1: Register = Fixed(FIRST_STAGING + 1);
const W2: Register = Fixed(FIRST_STAGING + 2);
const W3: Register = Fixed(FIRST_STAGING + 3);
const W4: Register = Fixed(FIRST_STAGING + 4);
const W5: Register = Fixed(FIRST_STAGING + 5);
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
            .map(|position| self.wide_values[position].1)
            .map_err(|_| format!("missing Alpha 128-bit frame slot for {value:?}"))
    }

    pub(super) fn load_wide_pair(
        &mut self,
        value: ValueId,
        low: Register,
        high: Register,
    ) -> Result<(), String> {
        let slot = self.wide_value_slot(value)?;
        self.code.extend([
            Instruction::LocalAddress(slot),
            Instruction::Load(low, SCRATCH),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(high, SCRATCH),
        ]);
        Ok(())
    }

    pub(super) fn store_wide_pair(
        &mut self,
        destination: ValueId,
        low: Register,
        high: Register,
    ) -> Result<(), String> {
        let slot = self.wide_value_slot(destination)?;
        self.code.extend([
            Instruction::LocalAddress(slot),
            Instruction::Store(SCRATCH, low),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, high),
        ]);
        Ok(())
    }

    // Loads any integer `ValueId` (1..=64 or 128 bits) as a 128-bit `(low, high)` pair.
    fn load_as_wide_pair(
        &mut self,
        value: ValueId,
        signed: bool,
        low: Register,
        high: Register,
    ) -> Result<(), String> {
        if self.is_wide_value(value) {
            self.load_wide_pair(value, low, high)
        } else {
            self.code.push(Instruction::Mov(low, Value(value)));
            self.emit_extend_u64_to_wide_hi(low, high, signed);
            Ok(())
        }
    }

    // Computes the upper 64 bits for extending `low` to 128 bits.
    fn emit_extend_u64_to_wide_hi(&mut self, low: Register, high: Register, signed: bool) {
        if !signed {
            self.code.push(Instruction::Imm(high, 0));
            return;
        }
        let is_neg = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, 0),
            Instruction::JumpLess(low, SCRATCH, is_neg),
            Instruction::Imm(high, 0),
            Instruction::Jump(done),
            Instruction::Label(is_neg),
            Instruction::Imm(high, u64::MAX),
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

    // Sets `destination` to 1 if `source` has bit 63 set (`source < 0` signed), else 0.
    // Clobbers `SCRATCH`.
    fn emit_high_bit(&mut self, destination: Register, source: Register) {
        let is_neg = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, 0),
            Instruction::JumpLess(source, SCRATCH, is_neg),
            Instruction::Imm(destination, 0),
            Instruction::Jump(done),
            Instruction::Label(is_neg),
            Instruction::Imm(destination, 1),
            Instruction::Label(done),
        ]);
    }

    // Negates `(low, high)` in place (128-bit two's complement).
    // Clobbers `SCRATCH`, `RIGHT_SCRATCH`.
    fn emit_negate_wide(&mut self, low: Register, high: Register) {
        let no_borrow = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, 0),
            Instruction::Sub(SCRATCH, low),
            Instruction::Mov(low, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 0),
            Instruction::Sub(RIGHT_SCRATCH, high),
            Instruction::Mov(high, RIGHT_SCRATCH),
            Instruction::JumpZero(low, no_borrow),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(high, SCRATCH),
            Instruction::Label(no_borrow),
        ]);
    }

    // Computes `(left * right) >>u 64` into `destination` (unsigned 64x64 -> high 64 bits).
    // Inputs `left`, `right` must not alias `SCRATCH`/`RIGHT_SCRATCH`/`AUXILIARY`/`TEMP1`/`W4..W11`.
    fn emit_mul_hi_u64(&mut self, destination: Register, left: Register, right: Register) {
        if left != W10 {
            self.code.push(Instruction::Mov(W10, left));
        }
        if right != W11 {
            self.code.push(Instruction::Mov(W11, right));
        }
        self.call_helper(AlphaRuntimeHelper::WideMulHiU64);
        if destination != W9 {
            self.code.push(Instruction::Mov(destination, W9));
        }
    }

    // Unsigned 128-bit restoring binary division:
    // Inputs: dividend `(W0=lo, W1=hi)`, divisor `(W2=lo, W3=hi)`.
    // Outputs: quotient `(W0=lo, W1=hi)`, remainder `(W4=lo, W5=hi)`.
    // Traps on division by zero.
    fn emit_div_rem_u128(&mut self) {
        self.call_helper(AlphaRuntimeHelper::WideDivRemU128);
    }

    pub(super) fn wide_constant(
        &mut self,
        destination: ValueId,
        value: IntegerValue,
    ) -> Result<(), String> {
        let bits = match value {
            IntegerValue::Signed(signed_value) => signed_value as u128,
            IntegerValue::Unsigned(unsigned_value) => unsigned_value,
        };
        let low = bits as u64;
        let high = (bits >> 64) as u64;
        self.code
            .extend([Instruction::Imm(TEMP1, low), Instruction::Imm(TEMP2, high)]);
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
                    .map(|index| self.value_types[index].1)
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
        operation: BitwiseOp,
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        self.load_wide_pair(left, W0, W1)?;
        self.load_wide_pair(right, W2, W3)?;
        self.bitwise_regs(operation, W4, W0, W2);
        self.bitwise_regs(operation, W5, W1, W3);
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
        // O(1) constant shift fast path when `count` is a known compile-time constant.
        if !self.is_wide_value(count)
            && let Some(raw_count) = self.known_constant(count)
            && (wrapping || raw_count < 128)
        {
            let shift = if wrapping {
                (raw_count & 127) as u8
            } else {
                raw_count as u8
            };
            if shift == 0 {
                return self.store_wide_pair(result, W0, W1);
            }
            if shift >= 64 {
                let rem = shift - 64;
                if !right {
                    self.code.push(Instruction::Mov(SCRATCH, W0));
                    if rem > 0 {
                        self.shift_left_const(rem);
                    }
                    self.code
                        .extend([Instruction::Mov(W1, SCRATCH), Instruction::Imm(W0, 0)]);
                } else {
                    self.code.push(Instruction::Mov(SCRATCH, W1));
                    if rem > 0 {
                        self.shift_right_const(rem, signed);
                    }
                    self.code.push(Instruction::Mov(W0, SCRATCH));
                    self.emit_extend_u64_to_wide_hi(W0, W1, signed);
                }
                return self.store_wide_pair(result, W0, W1);
            }
            // `1 <= shift <= 63`: pure O(1) cross-word constant shift.
            let inv = 64 - shift;
            if !right {
                self.code.push(Instruction::Mov(SCRATCH, W1));
                self.shift_left_const(shift);
                self.code.push(Instruction::Mov(W1, SCRATCH));
                self.code.push(Instruction::Mov(SCRATCH, W0));
                self.shift_right_const(inv, false);
                self.code.push(Instruction::Add(W1, SCRATCH));
                self.code.push(Instruction::Mov(SCRATCH, W0));
                self.shift_left_const(shift);
                self.code.push(Instruction::Mov(W0, SCRATCH));
            } else {
                self.code.push(Instruction::Mov(SCRATCH, W0));
                self.shift_right_const(shift, false);
                self.code.push(Instruction::Mov(W0, SCRATCH));
                self.code.push(Instruction::Mov(SCRATCH, W1));
                self.shift_left_const(inv);
                self.code.push(Instruction::Add(W0, SCRATCH));
                self.code.push(Instruction::Mov(SCRATCH, W1));
                self.shift_right_const(shift, signed);
                self.code.push(Instruction::Mov(W1, SCRATCH));
            }
            return self.store_wide_pair(result, W0, W1);
        }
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

        // O(1) word-swap fast path when shift count >= 64: shifts by 64 bits
        // in one step, cutting max loop iterations from 127 to 63 and making
        // `<< 64` / `>> 64` execute with zero loop iterations.
        let less_than_64 = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, 64),
            Instruction::JumpLess(W2, SCRATCH, less_than_64),
            Instruction::Sub(W2, SCRATCH),
        ]);
        if !right {
            self.code
                .extend([Instruction::Mov(W1, W0), Instruction::Imm(W0, 0)]);
        } else {
            self.code.push(Instruction::Mov(W0, W1));
            self.emit_extend_u64_to_wide_hi(W0, W1, signed);
        }
        self.code.push(Instruction::Label(less_than_64));

        // O(log n) cross-word shift for remaining `1 <= W2 <= 63` via 64-bit
        // binary-exponentiation shift helpers (`W0..W3` are preserved across helpers).
        let done = self.label();
        self.code.extend([
            Instruction::JumpZero(W2, done),
            Instruction::Imm(W3, 64),
            Instruction::Sub(W3, W2),
        ]);
        if !right {
            self.code.extend([
                Instruction::Mov(SCRATCH, W1),
                Instruction::Mov(RIGHT_SCRATCH, W2),
            ]);
            self.call_helper(AlphaRuntimeHelper::ShiftLeft64);
            self.code.extend([
                Instruction::Mov(W1, SCRATCH),
                Instruction::Mov(SCRATCH, W0),
                Instruction::Mov(RIGHT_SCRATCH, W3),
            ]);
            self.call_helper(AlphaRuntimeHelper::ShiftRightU64);
            self.code.extend([
                Instruction::Add(W1, SCRATCH),
                Instruction::Mov(SCRATCH, W0),
                Instruction::Mov(RIGHT_SCRATCH, W2),
            ]);
            self.call_helper(AlphaRuntimeHelper::ShiftLeft64);
            self.code.push(Instruction::Mov(W0, SCRATCH));
        } else {
            self.code.extend([
                Instruction::Mov(SCRATCH, W0),
                Instruction::Mov(RIGHT_SCRATCH, W2),
            ]);
            self.call_helper(AlphaRuntimeHelper::ShiftRightU64);
            self.code.extend([
                Instruction::Mov(W0, SCRATCH),
                Instruction::Mov(SCRATCH, W1),
                Instruction::Mov(RIGHT_SCRATCH, W3),
            ]);
            self.call_helper(AlphaRuntimeHelper::ShiftLeft64);
            self.code.extend([
                Instruction::Add(W0, SCRATCH),
                Instruction::Mov(SCRATCH, W1),
                Instruction::Mov(RIGHT_SCRATCH, W2),
            ]);
            self.call_helper(if signed {
                AlphaRuntimeHelper::ShiftRightI64
            } else {
                AlphaRuntimeHelper::ShiftRightU64
            });
            self.code.push(Instruction::Mov(W1, SCRATCH));
        }
        self.code.push(Instruction::Label(done));
        self.store_wide_pair(result, W0, W1)
    }

    pub(super) fn wide_bit_op(
        &mut self,
        operation: semantic_vocabulary::ScalarBitOperation,
        result: ValueId,
        operand: ValueId,
    ) -> Result<(), String> {
        use semantic_vocabulary::ScalarBitOperation;

        self.load_wide_pair(operand, W0, W1)?;
        match operation {
            ScalarBitOperation::LeadingZeros => {
                let hi_zero = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(W1, hi_zero),
                    Instruction::Mov(SCRATCH, W1),
                    Instruction::Imm(TEMP2, 64),
                ]);
                self.call_helper(AlphaRuntimeHelper::Clz64);
                self.code.extend([
                    Instruction::Jump(done),
                    Instruction::Label(hi_zero),
                    Instruction::Mov(SCRATCH, W0),
                    Instruction::Imm(TEMP2, 64),
                ]);
                self.call_helper(AlphaRuntimeHelper::Clz64);
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, 64),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Label(done),
                ]);
                if self.is_wide_value(result) {
                    self.code.push(Instruction::Imm(W1, 0));
                    self.store_wide_pair(result, SCRATCH, W1)
                } else {
                    self.code.push(Instruction::Mov(Value(result), SCRATCH));
                    Ok(())
                }
            }
            ScalarBitOperation::TrailingZeros => {
                let lo_zero = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(W0, lo_zero),
                    Instruction::Mov(SCRATCH, W0),
                    Instruction::Imm(TEMP5, 64),
                ]);
                self.call_helper(AlphaRuntimeHelper::Ctz64);
                self.code.extend([
                    Instruction::Jump(done),
                    Instruction::Label(lo_zero),
                    Instruction::Mov(SCRATCH, W1),
                    Instruction::Imm(TEMP5, 64),
                ]);
                self.call_helper(AlphaRuntimeHelper::Ctz64);
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, 64),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Label(done),
                ]);
                if self.is_wide_value(result) {
                    self.code.push(Instruction::Imm(W1, 0));
                    self.store_wide_pair(result, SCRATCH, W1)
                } else {
                    self.code.push(Instruction::Mov(Value(result), SCRATCH));
                    Ok(())
                }
            }
            ScalarBitOperation::CountOnes => {
                self.code.push(Instruction::Mov(SCRATCH, W0));
                self.call_helper(AlphaRuntimeHelper::Popcnt64);
                self.code
                    .extend([Instruction::Mov(W2, SCRATCH), Instruction::Mov(SCRATCH, W1)]);
                self.call_helper(AlphaRuntimeHelper::Popcnt64);
                self.code.push(Instruction::Add(SCRATCH, W2));
                if self.is_wide_value(result) {
                    self.code.push(Instruction::Imm(W1, 0));
                    self.store_wide_pair(result, SCRATCH, W1)
                } else {
                    self.code.push(Instruction::Mov(Value(result), SCRATCH));
                    Ok(())
                }
            }
            ScalarBitOperation::SwapBytes => {
                self.code
                    .extend([Instruction::Mov(SCRATCH, W0), Instruction::Imm(TEMP2, 8)]);
                self.call_helper(AlphaRuntimeHelper::SwapBytes);
                self.code.extend([
                    Instruction::Mov(W2, SCRATCH),
                    Instruction::Mov(SCRATCH, W1),
                    Instruction::Imm(TEMP2, 8),
                ]);
                self.call_helper(AlphaRuntimeHelper::SwapBytes);
                self.code.push(Instruction::Mov(W0, SCRATCH));
                self.store_wide_pair(result, W0, W2)
            }
        }
    }

    // Multiplies unsigned 128-bit `(W0, W1) * (W2, W3)` into `(TEMP5=lo, TEMP6=hi)`,
    // jumping to `overflow` iff the exact product is `>= 2^128`.
    // Preserves `TEMP2` and `W0..W3`.
    fn emit_mul_u128_checked(&mut self, overflow: super::Label) {
        let check_w3 = self.label();
        let w1_only = self.label();
        let w1_hi_ok = self.label();
        let w3_hi_ok = self.label();
        let mul_ok = self.label();
        self.emit_mul_hi_u64(TEMP6, W0, W2);
        self.code.extend([
            Instruction::Mov(TEMP5, W0),
            Instruction::Mul(TEMP5, W2),
            Instruction::JumpZero(W1, check_w3),
            Instruction::JumpZero(W3, w1_only),
            Instruction::Jump(overflow),
            Instruction::Label(w1_only),
        ]);
        self.emit_mul_hi_u64(TEMP7, W1, W2);
        self.code.extend([
            Instruction::JumpZero(TEMP7, w1_hi_ok),
            Instruction::Jump(overflow),
            Instruction::Label(w1_hi_ok),
            Instruction::Mov(TEMP7, W1),
            Instruction::Mul(TEMP7, W2),
            Instruction::Add(TEMP6, TEMP7),
        ]);
        self.emit_jump_u64_less(TEMP6, TEMP7, overflow);
        self.code.extend([
            Instruction::Jump(mul_ok),
            Instruction::Label(check_w3),
            Instruction::JumpZero(W3, mul_ok),
        ]);
        self.emit_mul_hi_u64(TEMP7, W0, W3);
        self.code.extend([
            Instruction::JumpZero(TEMP7, w3_hi_ok),
            Instruction::Jump(overflow),
            Instruction::Label(w3_hi_ok),
            Instruction::Mov(TEMP7, W0),
            Instruction::Mul(TEMP7, W3),
            Instruction::Add(TEMP6, TEMP7),
        ]);
        self.emit_jump_u64_less(TEMP6, TEMP7, overflow);
        self.code.push(Instruction::Label(mul_ok));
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
        match (operator, signed) {
            (SaturatingOperator::Add, false) => {
                self.load_wide_pair(left, W0, W1)?;
                self.load_wide_pair(right, W2, W3)?;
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
                self.load_wide_pair(left, W0, W1)?;
                self.load_wide_pair(right, W2, W3)?;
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
            (SaturatingOperator::Add, true) => {
                self.load_wide_pair(left, W0, W1)?;
                self.load_wide_pair(right, W2, W3)?;
                let has_carry = self.label();
                let no_carry = self.label();
                let same_sign = self.label();
                let clamp_max = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(W4, W0),
                    Instruction::Add(W4, W2),
                    Instruction::Mov(W5, W1),
                    Instruction::Add(W5, W3),
                ]);
                self.emit_jump_u64_less(W4, W0, has_carry);
                self.code.extend([
                    Instruction::Jump(no_carry),
                    Instruction::Label(has_carry),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(W5, SCRATCH),
                    Instruction::Label(no_carry),
                ]);
                // Signed add overflows iff sign(a) == sign(b) && sign(res) != sign(a).
                self.emit_high_bit(TEMP5, W1);
                self.emit_high_bit(TEMP6, W3);
                self.emit_high_bit(TEMP7, W5);
                self.code.extend([
                    Instruction::JumpEqual(TEMP5, TEMP6, same_sign),
                    Instruction::Jump(done),
                    Instruction::Label(same_sign),
                    Instruction::JumpEqual(TEMP5, TEMP7, done),
                    Instruction::JumpZero(TEMP5, clamp_max),
                    Instruction::Imm(W4, 0),
                    Instruction::Imm(W5, 1u64 << 63),
                    Instruction::Jump(done),
                    Instruction::Label(clamp_max),
                    Instruction::Imm(W4, u64::MAX),
                    Instruction::Imm(W5, (1u64 << 63) - 1),
                    Instruction::Label(done),
                ]);
                self.store_wide_pair(result, W4, W5)
            }
            (SaturatingOperator::Subtract, true) => {
                self.load_wide_pair(left, W0, W1)?;
                self.load_wide_pair(right, W2, W3)?;
                let has_borrow = self.label();
                let no_borrow = self.label();
                let clamp_max = self.label();
                let done = self.label();
                self.code.extend([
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
                ]);
                // Signed sub overflows iff sign(a) != sign(b) && sign(res) != sign(a).
                self.emit_high_bit(TEMP5, W1);
                self.emit_high_bit(TEMP6, W3);
                self.emit_high_bit(TEMP7, W5);
                self.code.extend([
                    Instruction::JumpEqual(TEMP5, TEMP6, done),
                    Instruction::JumpEqual(TEMP5, TEMP7, done),
                    Instruction::JumpZero(TEMP5, clamp_max),
                    Instruction::Imm(W4, 0),
                    Instruction::Imm(W5, 1u64 << 63),
                    Instruction::Jump(done),
                    Instruction::Label(clamp_max),
                    Instruction::Imm(W4, u64::MAX),
                    Instruction::Imm(W5, (1u64 << 63) - 1),
                    Instruction::Label(done),
                ]);
                self.store_wide_pair(result, W4, W5)
            }
            (SaturatingOperator::Multiply, false) => {
                self.load_wide_pair(left, W0, W1)?;
                self.load_wide_pair(right, W2, W3)?;
                let overflow = self.label();
                let done = self.label();
                self.emit_mul_u128_checked(overflow);
                self.code.extend([
                    Instruction::Jump(done),
                    Instruction::Label(overflow),
                    Instruction::Imm(TEMP5, u64::MAX),
                    Instruction::Imm(TEMP6, u64::MAX),
                    Instruction::Label(done),
                ]);
                self.store_wide_pair(result, TEMP5, TEMP6)
            }
            (SaturatingOperator::Multiply, true) => {
                self.load_wide_pair(left, W0, W1)?;
                self.load_wide_pair(right, W2, W3)?;
                let a_pos = self.label();
                let b_pos = self.label();
                let same_sign = self.label();
                let sign_ready = self.label();
                let res_positive = self.label();
                let check_neg_msb = self.label();
                let check_neg_lo = self.label();
                let overflow = self.label();
                let clamp_pos_max = self.label();
                let done = self.label();
                self.emit_high_bit(TEMP2, W1);
                self.code.push(Instruction::JumpZero(TEMP2, a_pos));
                self.emit_negate_wide(W0, W1);
                self.code.push(Instruction::Label(a_pos));
                self.emit_high_bit(TEMP7, W3);
                self.code.push(Instruction::JumpZero(TEMP7, b_pos));
                self.emit_negate_wide(W2, W3);
                self.code.extend([
                    Instruction::Label(b_pos),
                    Instruction::JumpEqual(TEMP2, TEMP7, same_sign),
                    Instruction::Imm(TEMP2, 1),
                    Instruction::Jump(sign_ready),
                    Instruction::Label(same_sign),
                    Instruction::Imm(TEMP2, 0),
                    Instruction::Label(sign_ready),
                ]);
                self.emit_mul_u128_checked(overflow);
                self.code.extend([
                    Instruction::JumpZero(TEMP2, res_positive),
                    // Negative result: magnitude <= 2^127 is valid (exact 2^127 is i128::MIN).
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpLess(TEMP6, SCRATCH, check_neg_msb),
                ]);
                self.emit_negate_wide(TEMP5, TEMP6);
                self.code.extend([
                    Instruction::Jump(done),
                    Instruction::Label(check_neg_msb),
                    Instruction::Imm(SCRATCH, 1u64 << 63),
                    Instruction::JumpEqual(TEMP6, SCRATCH, check_neg_lo),
                    Instruction::Jump(overflow),
                    Instruction::Label(check_neg_lo),
                    Instruction::JumpZero(TEMP5, done),
                    Instruction::Jump(overflow),
                    Instruction::Label(res_positive),
                    // Positive result: magnitude must fit in 127 bits (bit 127 == 0).
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpLess(TEMP6, SCRATCH, overflow),
                    Instruction::Jump(done),
                    Instruction::Label(overflow),
                    Instruction::JumpZero(TEMP2, clamp_pos_max),
                    Instruction::Imm(TEMP5, 0),
                    Instruction::Imm(TEMP6, 1u64 << 63),
                    Instruction::Jump(done),
                    Instruction::Label(clamp_pos_max),
                    Instruction::Imm(TEMP5, u64::MAX),
                    Instruction::Imm(TEMP6, (1u64 << 63) - 1),
                    Instruction::Label(done),
                ]);
                self.store_wide_pair(result, TEMP5, TEMP6)
            }
            (SaturatingOperator::Divide { .. }, false) => {
                self.wide_arithmetic(Operator::Divide, integer, result, left, right)
            }
            (SaturatingOperator::Remainder { .. }, _) => {
                self.wide_arithmetic(Operator::Remainder, integer, result, left, right)
            }
            (SaturatingOperator::Divide { .. }, true) => {
                // Signed 128-bit division only overflows on `i128::MIN / -1`, which saturates to `i128::MAX`.
                self.load_wide_pair(left, W0, W1)?;
                self.load_wide_pair(right, W2, W3)?;
                let check_w1 = self.label();
                let check_w2 = self.label();
                let check_w3 = self.label();
                let normal_div = self.label();
                let is_min_div_neg1 = self.label();
                let n_done = self.label();
                let d_done = self.label();
                let quot_done = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(W0, check_w1),
                    Instruction::Jump(normal_div),
                    Instruction::Label(check_w1),
                    Instruction::Imm(SCRATCH, 1u64 << 63),
                    Instruction::JumpEqual(W1, SCRATCH, check_w2),
                    Instruction::Jump(normal_div),
                    Instruction::Label(check_w2),
                    Instruction::Imm(SCRATCH, u64::MAX),
                    Instruction::JumpEqual(W2, SCRATCH, check_w3),
                    Instruction::Jump(normal_div),
                    Instruction::Label(check_w3),
                    Instruction::JumpEqual(W3, SCRATCH, is_min_div_neg1),
                    Instruction::Label(normal_div),
                ]);
                self.emit_high_bit(TEMP6, W1);
                self.code.push(Instruction::JumpZero(TEMP6, n_done));
                self.emit_negate_wide(W0, W1);
                self.code.push(Instruction::Label(n_done));
                self.emit_high_bit(TEMP7, W3);
                self.code.push(Instruction::JumpZero(TEMP7, d_done));
                self.emit_negate_wide(W2, W3);
                self.code.push(Instruction::Label(d_done));
                self.emit_div_rem_u128();
                self.code
                    .push(Instruction::JumpEqual(TEMP6, TEMP7, quot_done));
                self.emit_negate_wide(W0, W1);
                self.code.extend([
                    Instruction::Label(quot_done),
                    Instruction::Jump(done),
                    Instruction::Label(is_min_div_neg1),
                    Instruction::Imm(W0, u64::MAX),
                    Instruction::Imm(W1, (1u64 << 63) - 1),
                    Instruction::Label(done),
                ]);
                self.store_wide_pair(result, W0, W1)
            }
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
            let low = Fixed(FIRST_STAGING + (index * 2) as u8);
            let high = Fixed(FIRST_STAGING + (index * 2 + 1) as u8);
            self.load_wide_pair(source, low, high)?;
        }
        for (index, &(destination, _)) in copies.iter().enumerate() {
            let low = Fixed(FIRST_STAGING + (index * 2) as u8);
            let high = Fixed(FIRST_STAGING + (index * 2 + 1) as u8);
            self.store_wide_pair(destination, low, high)?;
        }
        Ok(())
    }
}
