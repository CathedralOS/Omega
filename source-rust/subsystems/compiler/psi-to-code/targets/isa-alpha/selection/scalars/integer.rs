// Lowers integer comparisons, exact/wrapping/saturating/trapping arithmetic,
// bitwise ops, shifts, and bit-counting onto Alpha's signed-only 64-bit ALU.

use legalized_operations::{
    LegalizedExactIntegerOperator as Operator, LegalizedSaturatingOperator as SaturatingOperator,
    LegalizedScalarComparison as Comparison,
};
use semantic_vocabulary::{ClosedScalarType, IntegerSign, ScalarBitOperation};
use target_vocabulary::{SaturatingCarrier, TrappingForm, TrappingOperation};

use super::{
    AUXILIARY, AlphaRuntimeHelper, Instruction, IntegerType, RIGHT_SCRATCH, Register, SCRATCH,
    Selector, TEMP1, TEMP2, TEMP3, TEMP5, TEMP6, TEMP7, Value, ValueId,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BitwiseOp {
    And,
    Or,
    Xor,
}

pub(super) fn width(integer: IntegerType) -> Result<u16, String> {
    integer
        .bits()
        .filter(|bits| (1..=64).contains(bits) || *bits == 128)
        .ok_or_else(|| format!("Alpha requires a fixed 1..64 or 128 bit integer, got {integer:?}"))
}

pub(super) fn is_wide_integer(scalar: ClosedScalarType) -> bool {
    matches!(scalar, ClosedScalarType::Integer(int) if int.bits() == 128)
}

impl Selector<'_> {
    pub(super) fn compare(
        &mut self,
        predicate: Comparison,
        types: [ClosedScalarType; 2],
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        if self.is_wide_value(left) || self.is_wide_value(right) {
            return self.wide_compare(predicate, types, result, left, right);
        }
        if left == right {
            self.code.push(Instruction::Imm(
                Value(result),
                u64::from(matches!(
                    predicate,
                    Comparison::Equal | Comparison::LessOrEqual
                )),
            ));
            return Ok(());
        }
        let equal = predicate == Comparison::Equal;
        let invert = predicate == Comparison::LessOrEqual;
        let done = self.label();
        let (mut left_register, mut right_register) = (Value(left), Value(right));
        let mut mixed_signedness = false;

        if let [
            ClosedScalarType::Integer(left_type),
            ClosedScalarType::Integer(right_type),
        ] = types
        {
            let left_signed = left_type.as_checking().sign() == IntegerSign::Signed;
            let right_signed = right_type.as_checking().sign() == IntegerSign::Signed;
            if left_signed != right_signed {
                mixed_signedness = true;
                // A negative signed operand orders before every unsigned value.
                // Otherwise compare the original bits as unsigned.
                let negative = if left_signed {
                    left_register
                } else {
                    right_register
                };
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::Imm(AUXILIARY, u64::from(!equal && left_signed)),
                    Instruction::JumpLess(negative, SCRATCH, done),
                ]);
            }
            if !(equal || left_signed && right_signed) {
                // Toggling the high bit maps unsigned order to Alpha's signed JLT.
                self.code.extend([
                    Instruction::Imm(SCRATCH, 1 << 63),
                    Instruction::Imm(RIGHT_SCRATCH, 1 << 63),
                    Instruction::Add(SCRATCH, left_register),
                    Instruction::Add(RIGHT_SCRATCH, right_register),
                ]);
                (left_register, right_register) = (SCRATCH, RIGHT_SCRATCH);
            }
        }

        // a <= b is !(b < a). Keep the boolean in scratch until both sources
        // have been read because the allocator may reuse one of their homes.
        self.code
            .push(Instruction::Imm(AUXILIARY, u64::from(!invert)));
        self.code.push(if equal {
            if !mixed_signedness && self.known_constant(right) == Some(0) {
                Instruction::JumpZero(left_register, done)
            } else if !mixed_signedness && self.known_constant(left) == Some(0) {
                Instruction::JumpZero(right_register, done)
            } else {
                Instruction::JumpEqual(left_register, right_register, done)
            }
        } else if invert {
            Instruction::JumpLess(right_register, left_register, done)
        } else {
            Instruction::JumpLess(left_register, right_register, done)
        });
        self.code.extend([
            Instruction::Imm(AUXILIARY, u64::from(invert)),
            Instruction::Label(done),
            Instruction::Mov(Value(result), AUXILIARY),
        ]);
        Ok(())
    }

    pub(super) fn arithmetic(
        &mut self,
        operator: Operator,
        wrapping: bool,
        integer: IntegerType,
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let bits = width(integer)?;
        if bits == 128 {
            return self.wide_arithmetic(operator, integer, result, left, right);
        }
        let signed = integer.sign() == IntegerSign::Signed;
        let left_const = self.known_constant(left);
        let right_const = self.known_constant(right);
        match operator {
            Operator::Add => {
                if right_const == Some(0) {
                    self.code.push(Instruction::Mov(Value(result), Value(left)));
                    return Ok(());
                }
                if left_const == Some(0) {
                    self.code
                        .push(Instruction::Mov(Value(result), Value(right)));
                    return Ok(());
                }
            }
            Operator::Subtract => {
                if right_const == Some(0) {
                    self.code.push(Instruction::Mov(Value(result), Value(left)));
                    return Ok(());
                }
            }
            Operator::Multiply => {
                if left_const == Some(0) || right_const == Some(0) {
                    self.code.push(Instruction::Imm(Value(result), 0));
                    return Ok(());
                }
                if right_const == Some(1) {
                    self.code.push(Instruction::Mov(Value(result), Value(left)));
                    return Ok(());
                }
                if left_const == Some(1) {
                    self.code
                        .push(Instruction::Mov(Value(result), Value(right)));
                    return Ok(());
                }
                if right_const == Some(2) || left_const == Some(2) {
                    let doubled = if right_const == Some(2) { left } else { right };
                    self.code.extend([
                        Instruction::Mov(SCRATCH, Value(doubled)),
                        Instruction::Add(SCRATCH, SCRATCH),
                    ]);
                    if bits < 64 && wrapping {
                        self.wrap(bits, signed);
                    }
                    self.code.push(Instruction::Mov(Value(result), SCRATCH));
                    return Ok(());
                }
            }
            Operator::Divide => {
                if right_const == Some(1) {
                    self.code.push(Instruction::Mov(Value(result), Value(left)));
                    return Ok(());
                }
                if bits == 64 && signed && right_const == Some(u64::MAX) {
                    self.code.extend([
                        Instruction::Imm(SCRATCH, 0),
                        Instruction::Sub(SCRATCH, Value(left)),
                        Instruction::Mov(Value(result), SCRATCH),
                    ]);
                    return Ok(());
                }
                if bits == 64
                    && !signed
                    && let Some(divisor) = right_const
                    && divisor.is_power_of_two()
                    && divisor >= 2
                {
                    let shift = divisor.trailing_zeros() as u8;
                    self.code.push(Instruction::Mov(SCRATCH, Value(left)));
                    self.shift_right_const(shift, false);
                    self.code.push(Instruction::Mov(Value(result), SCRATCH));
                    return Ok(());
                }
            }
            Operator::Remainder => {
                if right_const == Some(1) || (bits == 64 && signed && right_const == Some(u64::MAX))
                {
                    self.code.push(Instruction::Imm(Value(result), 0));
                    return Ok(());
                }
                if bits == 64
                    && !signed
                    && let Some(divisor) = right_const
                    && divisor.is_power_of_two()
                    && divisor >= 2
                {
                    let shift = divisor.trailing_zeros() as u16;
                    self.code.push(Instruction::Mov(SCRATCH, Value(left)));
                    self.wrap(shift, false);
                    self.code.push(Instruction::Mov(Value(result), SCRATCH));
                    return Ok(());
                }
            }
        }
        self.code.push(Instruction::Mov(SCRATCH, Value(left)));
        let instruction = match operator {
            Operator::Add => Instruction::Add(SCRATCH, Value(right)),
            Operator::Subtract => Instruction::Sub(SCRATCH, Value(right)),
            Operator::Multiply => Instruction::Mul(SCRATCH, Value(right)),
            Operator::Divide => Instruction::Div(SCRATCH, Value(right)),
            Operator::Remainder => Instruction::Mod(SCRATCH, Value(right)),
        };
        if bits == 64 && matches!(operator, Operator::Divide | Operator::Remainder) {
            if !signed {
                self.code
                    .push(Instruction::Mov(RIGHT_SCRATCH, Value(right)));
                self.div_rem_u64(operator == Operator::Remainder);
            } else if right_const.is_some_and(|divisor| divisor != u64::MAX && divisor != 0) {
                self.code.push(instruction);
            } else {
                // Alpha traps on MIN / -1 and MIN % -1. Omega wrapping division
                // negates modulo 2^64, and even an exact remainder is zero.
                let minus_one = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(AUXILIARY, u64::MAX),
                    Instruction::JumpEqual(Value(right), AUXILIARY, minus_one),
                    instruction,
                    Instruction::Jump(done),
                    Instruction::Label(minus_one),
                    if operator == Operator::Divide {
                        Instruction::Mul(SCRATCH, AUXILIARY)
                    } else {
                        Instruction::Imm(SCRATCH, 0)
                    },
                    Instruction::Label(done),
                ]);
            }
        } else {
            self.code.push(instruction);
        }
        if bits < 64 && wrapping {
            self.wrap(bits, signed);
        }
        self.code.push(Instruction::Mov(Value(result), SCRATCH));
        Ok(())
    }

    pub(super) fn bitwise_not(
        &mut self,
        integer: IntegerType,
        result: ValueId,
        operand: ValueId,
    ) -> Result<(), String> {
        let bits = width(integer)?;
        if bits == 128 {
            return self.wide_bitwise_not(result, operand);
        }
        let signed = integer.sign() == IntegerSign::Signed;
        // Alpha has no bitwise instructions; in two's complement `~x == -1 - x`
        // for signed/64-bit values and `(2^bits - 1) - x` for narrow unsigned.
        let mask = if signed || bits == 64 {
            u64::MAX
        } else {
            (1u64 << bits) - 1
        };
        self.code.extend([
            Instruction::Imm(SCRATCH, mask),
            Instruction::Sub(SCRATCH, Value(operand)),
            Instruction::Mov(Value(result), SCRATCH),
        ]);
        Ok(())
    }

    pub(super) fn bitwise(
        &mut self,
        operation: BitwiseOp,
        integer: IntegerType,
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let bits = width(integer)?;
        if bits == 128 {
            return self.wide_bitwise(operation, result, left, right);
        }
        // O(1) immediate fast paths when either operand is a known scalar constant.
        let const_operand = self
            .known_constant(right)
            .map(|imm| (left, imm))
            .or_else(|| self.known_constant(left).map(|imm| (right, imm)));
        if let Some((variable, imm)) = const_operand {
            match operation {
                BitwiseOp::And => {
                    if imm == 0 {
                        self.code.push(Instruction::Imm(Value(result), 0));
                        return Ok(());
                    }
                    if imm == u64::MAX {
                        self.code
                            .push(Instruction::Mov(Value(result), Value(variable)));
                        return Ok(());
                    }
                    if let Some(mask_bits) = low_bit_mask_width(imm) {
                        self.code.push(Instruction::Mov(SCRATCH, Value(variable)));
                        self.wrap(mask_bits, false);
                        self.code.push(Instruction::Mov(Value(result), SCRATCH));
                        return Ok(());
                    }
                }
                BitwiseOp::Or => {
                    if imm == 0 {
                        self.code
                            .push(Instruction::Mov(Value(result), Value(variable)));
                        return Ok(());
                    }
                    if imm == u64::MAX {
                        self.code.push(Instruction::Imm(Value(result), u64::MAX));
                        return Ok(());
                    }
                }
                BitwiseOp::Xor => {
                    if imm == 0 {
                        self.code
                            .push(Instruction::Mov(Value(result), Value(variable)));
                        return Ok(());
                    }
                    if imm == u64::MAX {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, u64::MAX),
                            Instruction::Sub(SCRATCH, Value(variable)),
                            Instruction::Mov(Value(result), SCRATCH),
                        ]);
                        return Ok(());
                    }
                }
            }
        }
        // Canonically sign- or zero-extended narrow operands already agree
        // on all upper bits, so 64-bit bitwise AND/OR/XOR preserves extension.
        self.bitwise_regs(operation, Value(result), Value(left), Value(right));
        Ok(())
    }

    pub(super) fn bitwise_regs(
        &mut self,
        operation: BitwiseOp,
        destination: Register,
        left: Register,
        right: Register,
    ) {
        if left == RIGHT_SCRATCH && right == SCRATCH {
            self.code.extend([
                Instruction::Mov(TEMP1, SCRATCH),
                Instruction::Mov(SCRATCH, RIGHT_SCRATCH),
                Instruction::Mov(RIGHT_SCRATCH, TEMP1),
            ]);
        } else if right == SCRATCH {
            self.code.push(Instruction::Mov(RIGHT_SCRATCH, right));
            if left != SCRATCH {
                self.code.push(Instruction::Mov(SCRATCH, left));
            }
        } else {
            if left != SCRATCH {
                self.code.push(Instruction::Mov(SCRATCH, left));
            }
            if right != RIGHT_SCRATCH {
                self.code.push(Instruction::Mov(RIGHT_SCRATCH, right));
            }
        }
        let helper = match operation {
            BitwiseOp::And => AlphaRuntimeHelper::BitwiseAnd,
            BitwiseOp::Or => AlphaRuntimeHelper::BitwiseOr,
            BitwiseOp::Xor => AlphaRuntimeHelper::BitwiseXor,
        };
        self.call_helper(helper);
        if destination != TEMP1 {
            self.code.push(Instruction::Mov(destination, TEMP1));
        }
    }

    pub(super) fn shift(
        &mut self,
        right: bool,
        wrapping: bool,
        integer: IntegerType,
        count_signed: bool,
        result: ValueId,
        value: ValueId,
        count: ValueId,
    ) -> Result<(), String> {
        let bits = width(integer)?;
        if bits == 128 {
            return self.wide_shift(right, wrapping, integer, count_signed, result, value, count);
        }
        let signed = integer.sign() == IntegerSign::Signed;
        if let Some(raw_count) = self.known_constant(count) {
            let effective_count = if wrapping {
                if bits == 1 {
                    Some(0u8)
                } else if count_signed {
                    Some((raw_count as i64).rem_euclid(i64::from(bits)) as u8)
                } else {
                    Some((raw_count % u64::from(bits)) as u8)
                }
            } else if raw_count < u64::from(bits) {
                Some(raw_count as u8)
            } else {
                None
            };
            if let Some(shift_amount) = effective_count {
                self.code.push(Instruction::Mov(SCRATCH, Value(value)));
                if !right {
                    self.shift_left_const(shift_amount);
                    if bits < 64 && wrapping {
                        self.wrap(bits, signed);
                    }
                } else {
                    self.shift_right_const(shift_amount, signed);
                }
                self.code.push(Instruction::Mov(Value(result), SCRATCH));
                return Ok(());
            }
        }
        self.code.extend([
            Instruction::Mov(SCRATCH, Value(value)),
            Instruction::Mov(RIGHT_SCRATCH, Value(count)),
        ]);
        if wrapping {
            if bits == 1 {
                self.code.push(Instruction::Imm(RIGHT_SCRATCH, 0));
            } else if count_signed {
                let nonneg = self.label();
                self.code.extend([
                    Instruction::Imm(AUXILIARY, u64::from(bits)),
                    Instruction::Mod(RIGHT_SCRATCH, AUXILIARY),
                    Instruction::Imm(TEMP1, u64::MAX),
                    Instruction::JumpLess(TEMP1, RIGHT_SCRATCH, nonneg),
                    Instruction::Add(RIGHT_SCRATCH, AUXILIARY),
                    Instruction::Label(nonneg),
                ]);
            } else {
                // Reduce unsigned 64-bit count modulo declared width.
                self.code.extend([
                    Instruction::Mov(TEMP5, SCRATCH),
                    Instruction::Mov(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(bits)),
                ]);
                self.div_rem_u64(true);
                self.code.extend([
                    Instruction::Mov(RIGHT_SCRATCH, SCRATCH),
                    Instruction::Mov(SCRATCH, TEMP5),
                ]);
            }
        }
        if !right {
            self.shift_left_loop();
            if bits < 64 && wrapping {
                self.wrap(bits, signed);
            }
        } else {
            self.shift_right_loop(signed);
        }
        self.code.push(Instruction::Mov(Value(result), SCRATCH));
        Ok(())
    }

    // Unsigned 64-bit division/remainder: SCRATCH = n, RIGHT_SCRATCH = d.
    // Preserves TEMP5 so callers (such as wrapping shift reduction) can stash a value.
    pub(super) fn div_rem_u64(&mut self, is_rem: bool) {
        self.call_helper(if is_rem {
            AlphaRuntimeHelper::RemU64
        } else {
            AlphaRuntimeHelper::DivU64
        });
    }

    pub(super) fn wrap(&mut self, bits: u16, signed: bool) {
        // MOD leaves a dividend-signed remainder. First lift it into [0,2^n),
        // then sign extend from bit n-1 if the destination is signed.
        // For 63 bits every signed input already lies in [-2^63, 2^63), so
        // skip MOD (whose modulus 2^63 would be negative in Alpha's signed MOD).
        let nonnegative = self.label();
        let modulus = 1u64 << bits;
        self.code.push(Instruction::Imm(RIGHT_SCRATCH, modulus));
        if bits < 63 {
            self.code.push(Instruction::Mod(SCRATCH, RIGHT_SCRATCH));
        }
        self.code.extend([
            Instruction::Imm(AUXILIARY, u64::MAX),
            Instruction::JumpLess(AUXILIARY, SCRATCH, nonnegative),
            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            Instruction::Label(nonnegative),
        ]);
        if signed {
            let done = self.label();
            self.code.extend([
                Instruction::Imm(AUXILIARY, modulus / 2),
                Instruction::JumpLess(SCRATCH, AUXILIARY, done),
                Instruction::Sub(SCRATCH, RIGHT_SCRATCH),
                Instruction::Label(done),
            ]);
        }
    }

    pub(super) fn saturating_binary(
        &mut self,
        operator: SaturatingOperator,
        integer: IntegerType,
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let bits = width(integer)?;
        if bits == 128 {
            return self.wide_saturating_binary(operator, integer, result, left, right);
        }
        let signed = integer.sign() == IntegerSign::Signed;
        let (min, max) = carrier_bounds(bits, signed);
        self.code.extend([
            Instruction::Mov(SCRATCH, Value(left)),
            Instruction::Mov(RIGHT_SCRATCH, Value(right)),
        ]);
        match operator {
            SaturatingOperator::Add | SaturatingOperator::Subtract => {
                let is_sub = matches!(operator, SaturatingOperator::Subtract);
                if bits == 64 {
                    self.add_sub_64_checked(is_sub, signed, false);
                } else if bits == 63 && !signed {
                    // u63 inputs lie in [0, 2^63 - 1]: sum wraps negative iff > max;
                    // difference underflows iff a < b (both signed nonnegative).
                    let done = self.label();
                    if !is_sub {
                        let nonneg = self.label();
                        self.code.extend([
                            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                            Instruction::Imm(AUXILIARY, u64::MAX),
                            Instruction::JumpLess(AUXILIARY, SCRATCH, nonneg),
                            Instruction::Imm(SCRATCH, max),
                            Instruction::Label(nonneg),
                        ]);
                    } else {
                        let ok = self.label();
                        self.code.extend([
                            Instruction::JumpLess(SCRATCH, RIGHT_SCRATCH, ok),
                            Instruction::Sub(SCRATCH, RIGHT_SCRATCH),
                            Instruction::Jump(done),
                            Instruction::Label(ok),
                            Instruction::Imm(SCRATCH, 0),
                            Instruction::Label(done),
                        ]);
                    }
                } else {
                    self.code.push(if is_sub {
                        Instruction::Sub(SCRATCH, RIGHT_SCRATCH)
                    } else {
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH)
                    });
                    self.clamp_signed_range(min, max);
                }
            }
            SaturatingOperator::Multiply => {
                if (!signed && bits <= 31) || (signed && bits <= 32) {
                    // Product fits in signed 64-bit without overflow.
                    self.code.push(Instruction::Mul(SCRATCH, RIGHT_SCRATCH));
                    self.clamp_signed_range(min, max);
                } else {
                    self.mul_wide_checked(bits, signed, false);
                }
            }
            SaturatingOperator::Divide { .. } | SaturatingOperator::Remainder { .. } => {
                let is_rem = matches!(operator, SaturatingOperator::Remainder { .. });
                if !signed {
                    if bits == 64 {
                        self.div_rem_u64(is_rem);
                    } else {
                        self.code.push(if is_rem {
                            Instruction::Mod(SCRATCH, RIGHT_SCRATCH)
                        } else {
                            Instruction::Div(SCRATCH, RIGHT_SCRATCH)
                        });
                    }
                } else {
                    // Signed division only overflows on MIN / -1 -> MAX;
                    // remainder by -1 is always 0 without invoking Alpha's MIN % -1 trap.
                    let minus_one = self.label();
                    let not_min = self.label();
                    let done = self.label();
                    self.code.extend([
                        Instruction::Imm(AUXILIARY, u64::MAX),
                        Instruction::JumpEqual(RIGHT_SCRATCH, AUXILIARY, minus_one),
                        if is_rem {
                            Instruction::Mod(SCRATCH, RIGHT_SCRATCH)
                        } else {
                            Instruction::Div(SCRATCH, RIGHT_SCRATCH)
                        },
                        Instruction::Jump(done),
                        Instruction::Label(minus_one),
                    ]);
                    if is_rem {
                        self.code.push(Instruction::Imm(SCRATCH, 0));
                    } else {
                        self.code.extend([
                            Instruction::Imm(TEMP1, min),
                            Instruction::JumpEqual(SCRATCH, TEMP1, not_min),
                            Instruction::Mul(SCRATCH, AUXILIARY),
                            Instruction::Jump(done),
                            Instruction::Label(not_min),
                            Instruction::Imm(SCRATCH, max),
                        ]);
                    }
                    self.code.push(Instruction::Label(done));
                }
            }
        }
        self.code.push(Instruction::Mov(Value(result), SCRATCH));
        Ok(())
    }

    fn clamp_signed_range(&mut self, min: u64, max: u64) {
        let not_low = self.label();
        let not_high = self.label();
        self.code.extend([
            Instruction::Imm(AUXILIARY, min),
            Instruction::JumpLess(SCRATCH, AUXILIARY, not_low),
            Instruction::Jump(not_high),
            Instruction::Label(not_low),
            Instruction::Mov(SCRATCH, AUXILIARY),
            Instruction::Label(not_high),
        ]);
        let ok_high = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(AUXILIARY, max),
            Instruction::JumpLess(AUXILIARY, SCRATCH, ok_high),
            Instruction::Jump(done),
            Instruction::Label(ok_high),
            Instruction::Mov(SCRATCH, AUXILIARY),
            Instruction::Label(done),
        ]);
    }

    fn add_sub_64_checked(&mut self, is_sub: bool, signed: bool, trap_on_overflow: bool) {
        let done = self.label();
        if !signed {
            let overflow = self.label();
            if !is_sub {
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Add(TEMP1, RIGHT_SCRATCH),
                    Instruction::Imm(AUXILIARY, 1u64 << 63),
                    Instruction::Mov(TEMP2, TEMP1),
                    Instruction::Add(TEMP2, AUXILIARY),
                    Instruction::Mov(TEMP3, SCRATCH),
                    Instruction::Add(TEMP3, AUXILIARY),
                    Instruction::JumpLess(TEMP2, TEMP3, overflow),
                    Instruction::Mov(SCRATCH, TEMP1),
                    Instruction::Jump(done),
                    Instruction::Label(overflow),
                    if trap_on_overflow {
                        Instruction::Trap
                    } else {
                        Instruction::Imm(SCRATCH, u64::MAX)
                    },
                    Instruction::Label(done),
                ]);
            } else {
                self.code.extend([
                    Instruction::Imm(AUXILIARY, 1u64 << 63),
                    Instruction::Mov(TEMP2, SCRATCH),
                    Instruction::Add(TEMP2, AUXILIARY),
                    Instruction::Mov(TEMP3, RIGHT_SCRATCH),
                    Instruction::Add(TEMP3, AUXILIARY),
                    Instruction::JumpLess(TEMP2, TEMP3, overflow),
                    Instruction::Sub(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Jump(done),
                    Instruction::Label(overflow),
                    if trap_on_overflow {
                        Instruction::Trap
                    } else {
                        Instruction::Imm(SCRATCH, 0)
                    },
                    Instruction::Label(done),
                ]);
            }
            return;
        }
        let rhs_neg = self.label();
        let pos_overflow = self.label();
        let neg_overflow = self.label();
        self.code.extend([
            Instruction::Imm(TEMP1, 0),
            Instruction::JumpLess(RIGHT_SCRATCH, TEMP1, rhs_neg),
        ]);
        if !is_sub {
            self.code.extend([
                Instruction::Imm(AUXILIARY, i64::MAX as u64),
                Instruction::Sub(AUXILIARY, RIGHT_SCRATCH),
                Instruction::JumpLess(AUXILIARY, SCRATCH, pos_overflow),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                Instruction::Jump(done),
                Instruction::Label(rhs_neg),
                Instruction::Imm(AUXILIARY, i64::MIN as u64),
                Instruction::Sub(AUXILIARY, RIGHT_SCRATCH),
                Instruction::JumpLess(SCRATCH, AUXILIARY, neg_overflow),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                Instruction::Jump(done),
            ]);
        } else {
            self.code.extend([
                Instruction::Imm(AUXILIARY, i64::MIN as u64),
                Instruction::Add(AUXILIARY, RIGHT_SCRATCH),
                Instruction::JumpLess(SCRATCH, AUXILIARY, neg_overflow),
                Instruction::Sub(SCRATCH, RIGHT_SCRATCH),
                Instruction::Jump(done),
                Instruction::Label(rhs_neg),
                Instruction::Imm(AUXILIARY, i64::MAX as u64),
                Instruction::Add(AUXILIARY, RIGHT_SCRATCH),
                Instruction::JumpLess(AUXILIARY, SCRATCH, pos_overflow),
                Instruction::Sub(SCRATCH, RIGHT_SCRATCH),
                Instruction::Jump(done),
            ]);
        }
        self.code.extend([
            Instruction::Label(pos_overflow),
            if trap_on_overflow {
                Instruction::Trap
            } else {
                Instruction::Imm(SCRATCH, i64::MAX as u64)
            },
            Instruction::Jump(done),
            Instruction::Label(neg_overflow),
            if trap_on_overflow {
                Instruction::Trap
            } else {
                Instruction::Imm(SCRATCH, i64::MIN as u64)
            },
            Instruction::Label(done),
        ]);
    }

    // Overflow-checked multiplication for wide carriers (u32..u64, i33..i64)
    // via |a| * |b| <= limit <=> |a| <= floor(limit / |b|).
    fn mul_wide_checked(&mut self, bits: u16, signed: bool, trap_on_overflow: bool) {
        let (min, max) = carrier_bounds(bits, signed);
        let zero_out = self.label();
        let overflow = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::JumpZero(SCRATCH, zero_out),
            Instruction::JumpZero(RIGHT_SCRATCH, zero_out),
            Instruction::Mov(TEMP5, SCRATCH),
            Instruction::Mov(TEMP6, RIGHT_SCRATCH),
            Instruction::Imm(TEMP7, 0),
        ]);
        if signed {
            let left_nonneg = self.label();
            let right_nonneg = self.label();
            self.code.extend([
                Instruction::Imm(TEMP1, 0),
                Instruction::Imm(TEMP2, 1),
                Instruction::JumpLess(TEMP5, TEMP1, left_nonneg),
                Instruction::Jump(right_nonneg),
                Instruction::Label(left_nonneg),
                Instruction::Imm(AUXILIARY, 0),
                Instruction::Sub(AUXILIARY, TEMP5),
                Instruction::Mov(TEMP5, AUXILIARY),
                Instruction::Mov(AUXILIARY, TEMP2),
                Instruction::Sub(AUXILIARY, TEMP7),
                Instruction::Mov(TEMP7, AUXILIARY),
                Instruction::Label(right_nonneg),
            ]);
            let right_is_neg = self.label();
            let magnitudes_ready = self.label();
            self.code.extend([
                Instruction::JumpLess(TEMP6, TEMP1, right_is_neg),
                Instruction::Jump(magnitudes_ready),
                Instruction::Label(right_is_neg),
                Instruction::Imm(AUXILIARY, 0),
                Instruction::Sub(AUXILIARY, TEMP6),
                Instruction::Mov(TEMP6, AUXILIARY),
                Instruction::Mov(AUXILIARY, TEMP2),
                Instruction::Sub(AUXILIARY, TEMP7),
                Instruction::Mov(TEMP7, AUXILIARY),
                Instruction::Label(magnitudes_ready),
            ]);
            let pos_limit = max;
            let neg_limit = 1u64 << (bits - 1);
            let use_pos = self.label();
            let limit_ready = self.label();
            self.code.extend([
                Instruction::JumpZero(TEMP7, use_pos),
                Instruction::Imm(SCRATCH, neg_limit),
                Instruction::Jump(limit_ready),
                Instruction::Label(use_pos),
                Instruction::Imm(SCRATCH, pos_limit),
                Instruction::Label(limit_ready),
            ]);
        } else {
            self.code.push(Instruction::Imm(SCRATCH, max));
        }

        // Compute q = floor(limit / |b|); overflow iff q < |a| (unsigned).
        self.code.push(Instruction::Mov(RIGHT_SCRATCH, TEMP6));
        self.div_rem_u64(false);
        self.code.extend([
            Instruction::Imm(AUXILIARY, 1u64 << 63),
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Add(TEMP1, AUXILIARY),
            Instruction::Mov(TEMP2, TEMP5),
            Instruction::Add(TEMP2, AUXILIARY),
            Instruction::JumpLess(TEMP1, TEMP2, overflow),
            Instruction::Mov(SCRATCH, TEMP5),
            Instruction::Mul(SCRATCH, TEMP6),
        ]);
        if signed {
            self.code.extend([
                Instruction::JumpZero(TEMP7, done),
                Instruction::Imm(AUXILIARY, 0),
                Instruction::Sub(AUXILIARY, SCRATCH),
                Instruction::Mov(SCRATCH, AUXILIARY),
            ]);
        }
        self.code
            .extend([Instruction::Jump(done), Instruction::Label(overflow)]);
        if trap_on_overflow {
            self.code.push(Instruction::Trap);
        } else if signed {
            let sat_pos = self.label();
            self.code.extend([
                Instruction::JumpZero(TEMP7, sat_pos),
                Instruction::Imm(SCRATCH, min),
                Instruction::Jump(done),
                Instruction::Label(sat_pos),
                Instruction::Imm(SCRATCH, max),
            ]);
        } else {
            self.code.push(Instruction::Imm(SCRATCH, max));
        }
        self.code.extend([
            Instruction::Jump(done),
            Instruction::Label(zero_out),
            Instruction::Imm(SCRATCH, 0),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn trapping_binary(
        &mut self,
        form: TrappingForm,
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let carrier = form.carrier;
        let bits = carrier.bits();
        let signed = carrier.is_signed();
        let min = carrier.minimum_bits();
        let max = carrier.maximum_bits();
        self.code.extend([
            Instruction::Mov(SCRATCH, Value(left)),
            Instruction::Mov(RIGHT_SCRATCH, Value(right)),
        ]);
        match form.operation {
            TrappingOperation::Add | TrappingOperation::Subtract => {
                let is_sub = matches!(form.operation, TrappingOperation::Subtract);
                if bits == 64 {
                    self.add_sub_64_checked(is_sub, signed, true);
                } else {
                    self.code.push(if is_sub {
                        Instruction::Sub(SCRATCH, RIGHT_SCRATCH)
                    } else {
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH)
                    });
                    self.check_signed_range_or_trap(min, max);
                }
            }
            TrappingOperation::Multiply => {
                if (!signed && bits <= 31) || (signed && bits <= 32) {
                    self.code.push(Instruction::Mul(SCRATCH, RIGHT_SCRATCH));
                    self.check_signed_range_or_trap(min, max);
                } else {
                    self.mul_wide_checked(bits, signed, true);
                }
            }
            TrappingOperation::Divide | TrappingOperation::Remainder => {
                let is_rem = matches!(form.operation, TrappingOperation::Remainder);
                let trap = self.label();
                let ok = self.label();
                self.code.push(Instruction::JumpZero(RIGHT_SCRATCH, trap));
                if !signed {
                    if bits == 64 {
                        self.div_rem_u64(is_rem);
                    } else {
                        self.code.push(if is_rem {
                            Instruction::Mod(SCRATCH, RIGHT_SCRATCH)
                        } else {
                            Instruction::Div(SCRATCH, RIGHT_SCRATCH)
                        });
                    }
                    self.code.extend([
                        Instruction::Jump(ok),
                        Instruction::Label(trap),
                        Instruction::Trap,
                        Instruction::Label(ok),
                    ]);
                } else {
                    let do_div = self.label();
                    self.code.extend([
                        Instruction::Imm(AUXILIARY, u64::MAX),
                        Instruction::JumpEqual(RIGHT_SCRATCH, AUXILIARY, do_div),
                        if is_rem {
                            Instruction::Mod(SCRATCH, RIGHT_SCRATCH)
                        } else {
                            Instruction::Div(SCRATCH, RIGHT_SCRATCH)
                        },
                        Instruction::Jump(ok),
                        Instruction::Label(do_div),
                        // Trap on signed MIN /! -1 and MIN %! -1 for all signed widths.
                        Instruction::Imm(TEMP1, min),
                        Instruction::JumpEqual(SCRATCH, TEMP1, trap),
                        if is_rem {
                            Instruction::Imm(SCRATCH, 0)
                        } else {
                            Instruction::Mul(SCRATCH, AUXILIARY)
                        },
                        Instruction::Jump(ok),
                        Instruction::Label(trap),
                        Instruction::Trap,
                        Instruction::Label(ok),
                    ]);
                }
            }
            TrappingOperation::ShiftLeft => {
                // Count must satisfy 0 <= count < bits (in 64-bit signed order,
                // negative counts and unsigned counts >= 2^63 are < 0).
                let trap = self.label();
                let count_ok = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(TEMP1, 0),
                    Instruction::JumpLess(RIGHT_SCRATCH, TEMP1, trap),
                    Instruction::Imm(TEMP1, u64::from(bits)),
                    Instruction::JumpLess(RIGHT_SCRATCH, TEMP1, count_ok),
                    Instruction::Label(trap),
                    Instruction::Trap,
                    Instruction::Label(count_ok),
                ]);
                if bits < 64 {
                    // For narrow carriers (u8..u32, i8..i32) with count < bits,
                    // the exact shifted value fits in signed 64-bit without wrapping.
                    self.shift_left_loop();
                    self.check_signed_range_or_trap(min, max);
                } else {
                    // 64-bit round-trip overflow check: (x << k) >> k == x.
                    let rt_ok = self.label();
                    self.code.extend([
                        Instruction::Mov(TEMP5, SCRATCH),
                        Instruction::Mov(TEMP6, RIGHT_SCRATCH),
                    ]);
                    self.shift_left_loop();
                    self.code.extend([
                        Instruction::Mov(TEMP7, SCRATCH),
                        Instruction::Mov(RIGHT_SCRATCH, TEMP6),
                    ]);
                    self.shift_right_loop(signed);
                    self.code.extend([
                        Instruction::JumpEqual(SCRATCH, TEMP5, rt_ok),
                        Instruction::Trap,
                        Instruction::Label(rt_ok),
                        Instruction::Mov(SCRATCH, TEMP7),
                    ]);
                }
                self.code.push(Instruction::Label(done));
            }
            TrappingOperation::ShiftRight => {
                let trap = self.label();
                let count_ok = self.label();
                self.code.extend([
                    Instruction::Imm(TEMP1, 0),
                    Instruction::JumpLess(RIGHT_SCRATCH, TEMP1, trap),
                    Instruction::Imm(TEMP1, u64::from(bits)),
                    Instruction::JumpLess(RIGHT_SCRATCH, TEMP1, count_ok),
                    Instruction::Label(trap),
                    Instruction::Trap,
                    Instruction::Label(count_ok),
                ]);
                self.shift_right_loop(signed);
            }
            TrappingOperation::Convert { .. } => {
                return Err("Alpha trapping binary cannot execute Convert form".into());
            }
        }
        self.code.push(Instruction::Mov(Value(result), SCRATCH));
        Ok(())
    }

    pub(super) fn trapping_convert(
        &mut self,
        form: TrappingForm,
        source: SaturatingCarrier,
        result: ValueId,
        operand: ValueId,
    ) -> Result<(), String> {
        let TrappingOperation::Convert {
            source: form_source,
        } = form.operation
        else {
            return Err("Alpha trapping convert requires Convert form".into());
        };
        if form_source != source.sign() {
            return Err("Alpha trapping convert source sign mismatch".into());
        }
        let target = form.carrier;
        let target_signed = target.is_signed();
        let target_bits = target.bits();
        let min = target.minimum_bits();
        let max = target.maximum_bits();
        self.code.push(Instruction::Mov(SCRATCH, Value(operand)));
        match source.sign() {
            IntegerSign::Signed => {
                if target_signed {
                    if target_bits < 64 {
                        self.check_signed_range_or_trap(min, max);
                    }
                } else {
                    let trap = self.label();
                    let nonneg = self.label();
                    self.code.extend([
                        Instruction::Imm(AUXILIARY, 0),
                        Instruction::JumpLess(SCRATCH, AUXILIARY, trap),
                        Instruction::Jump(nonneg),
                        Instruction::Label(trap),
                        Instruction::Trap,
                        Instruction::Label(nonneg),
                    ]);
                    if target_bits < 64 {
                        self.check_signed_range_or_trap(0, max);
                    }
                }
            }
            IntegerSign::Unsigned => {
                if !(target_bits == 64 && !target_signed) {
                    // Target maximum is <= i64::MAX < 2^63, so unsigned input fits
                    // iff it is >= 0 and <= max in signed 64-bit order.
                    self.check_signed_range_or_trap(0, max);
                }
            }
        }
        self.code.push(Instruction::Mov(Value(result), SCRATCH));
        Ok(())
    }

    pub(super) fn bit_op(
        &mut self,
        operation: ScalarBitOperation,
        integer: IntegerType,
        result: ValueId,
        operand: ValueId,
    ) -> Result<(), String> {
        let bits = width(integer)?;
        if integer.sign() != IntegerSign::Unsigned {
            return Err(format!(
                "Alpha scalar bit operation requires an unsigned integer, got {integer:?}"
            ));
        }
        if bits == 128 {
            return self.wide_bit_op(operation, result, operand);
        }
        self.code.push(Instruction::Mov(SCRATCH, Value(operand)));
        match operation {
            ScalarBitOperation::LeadingZeros => {
                // Align the declared width's MSB to bit 63, then count zero bits.
                let pad = 64 - bits;
                if pad > 0 {
                    self.shift_left_const(pad as u8);
                }
                self.code.push(Instruction::Imm(TEMP2, u64::from(bits)));
                self.call_helper(AlphaRuntimeHelper::Clz64);
            }
            ScalarBitOperation::TrailingZeros => {
                self.code.push(Instruction::Imm(TEMP5, u64::from(bits)));
                self.call_helper(AlphaRuntimeHelper::Ctz64);
            }
            ScalarBitOperation::CountOnes => {
                self.call_helper(AlphaRuntimeHelper::Popcnt64);
            }
            ScalarBitOperation::SwapBytes => {
                if !matches!(bits, 8 | 16 | 32 | 64) {
                    return Err(format!(
                        "Alpha SwapBytes requires 8, 16, 32, or 64 bits, got {bits}"
                    ));
                }
                self.code.push(Instruction::Imm(TEMP2, u64::from(bits / 8)));
                self.call_helper(AlphaRuntimeHelper::SwapBytes);
            }
        }
        self.code.push(Instruction::Mov(Value(result), SCRATCH));
        Ok(())
    }

    fn check_signed_range_or_trap(&mut self, min: u64, max: u64) {
        let trap = self.label();
        let ok = self.label();
        self.code.extend([
            Instruction::Imm(AUXILIARY, min),
            Instruction::JumpLess(SCRATCH, AUXILIARY, trap),
            Instruction::Imm(AUXILIARY, max),
            Instruction::JumpLess(AUXILIARY, SCRATCH, trap),
            Instruction::Jump(ok),
            Instruction::Label(trap),
            Instruction::Trap,
            Instruction::Label(ok),
        ]);
    }

    pub(super) fn known_constant(&self, value: ValueId) -> Option<u64> {
        self.known_constants
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|idx| self.known_constants[idx].1)
    }

    pub(super) fn shift_left_const(&mut self, shift_amount: u8) {
        if shift_amount == 0 {
            return;
        }
        let factor = 1u64 << shift_amount;
        self.code.extend([
            Instruction::Imm(RIGHT_SCRATCH, factor),
            Instruction::Mul(SCRATCH, RIGHT_SCRATCH),
        ]);
    }

    pub(super) fn shift_right_const(&mut self, shift_amount: u8, signed: bool) {
        if shift_amount == 0 {
            return;
        }
        if shift_amount == 63 {
            let is_negative = self.label();
            let done = self.label();
            self.code.extend([
                Instruction::Imm(AUXILIARY, 0),
                Instruction::JumpLess(SCRATCH, AUXILIARY, is_negative),
                Instruction::Imm(SCRATCH, 0),
                Instruction::Jump(done),
                Instruction::Label(is_negative),
                Instruction::Imm(SCRATCH, if signed { u64::MAX } else { 1 }),
                Instruction::Label(done),
            ]);
            return;
        }
        let divisor = 1u64 << shift_amount;
        let is_negative = self.label();
        let done = self.label();
        if !signed {
            let high_bit = 1u64 << (63 - shift_amount);
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, divisor),
                Instruction::Imm(AUXILIARY, 0),
                Instruction::JumpLess(SCRATCH, AUXILIARY, is_negative),
                Instruction::Div(SCRATCH, RIGHT_SCRATCH),
                Instruction::Jump(done),
                Instruction::Label(is_negative),
                Instruction::Imm(AUXILIARY, 1u64 << 63),
                Instruction::Add(SCRATCH, AUXILIARY),
                Instruction::Div(SCRATCH, RIGHT_SCRATCH),
                Instruction::Imm(AUXILIARY, high_bit),
                Instruction::Add(SCRATCH, AUXILIARY),
                Instruction::Label(done),
            ]);
        } else {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, divisor),
                Instruction::Imm(AUXILIARY, 0),
                Instruction::JumpLess(SCRATCH, AUXILIARY, is_negative),
                Instruction::Div(SCRATCH, RIGHT_SCRATCH),
                Instruction::Jump(done),
                Instruction::Label(is_negative),
                Instruction::Mov(TEMP1, SCRATCH),
                Instruction::Mod(TEMP1, RIGHT_SCRATCH),
                Instruction::Div(SCRATCH, RIGHT_SCRATCH),
                Instruction::JumpZero(TEMP1, done),
                Instruction::Imm(AUXILIARY, 1),
                Instruction::Sub(SCRATCH, AUXILIARY),
                Instruction::Label(done),
            ]);
        }
    }

    fn shift_left_loop(&mut self) {
        self.call_helper(AlphaRuntimeHelper::ShiftLeft64);
    }

    fn shift_right_loop(&mut self, signed: bool) {
        self.call_helper(if signed {
            AlphaRuntimeHelper::ShiftRightI64
        } else {
            AlphaRuntimeHelper::ShiftRightU64
        });
    }
}

fn low_bit_mask_width(mask: u64) -> Option<u16> {
    if mask == 0 || mask == u64::MAX {
        return None;
    }
    let next = mask.wrapping_add(1);
    if next != 0 && (next & mask) == 0 {
        Some(next.trailing_zeros() as u16)
    } else {
        None
    }
}

fn carrier_bounds(bits: u16, signed: bool) -> (u64, u64) {
    if signed {
        if bits == 64 {
            (i64::MIN as u64, i64::MAX as u64)
        } else {
            let half = 1i64 << (bits - 1);
            ((-half) as u64, (half - 1) as u64)
        }
    } else if bits == 64 {
        (0, u64::MAX)
    } else {
        (0, (1u64 << bits) - 1)
    }
}
