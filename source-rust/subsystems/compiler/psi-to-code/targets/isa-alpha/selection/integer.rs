// Lowers integer comparisons, exact/wrapping/saturating/trapping arithmetic,
// bitwise ops, shifts, and bit-counting onto Alpha's signed-only 64-bit ALU.

use legalized_operations::{
    LegalizedExactIntegerOperator as Operator, LegalizedSaturatingOperator as SaturatingOperator,
    LegalizedScalarComparison as Comparison,
};
use semantic_vocabulary::{ClosedScalarType, IntegerSign, ScalarBitOperation};
use target_vocabulary::{SaturatingCarrier, TrappingForm, TrappingOperation};

use super::{
    AUXILIARY, Instruction, IntegerType, RIGHT_SCRATCH, Register, SCRATCH, Selector, TEMP1, TEMP2,
    TEMP3, TEMP4, TEMP5, TEMP6, TEMP7, Value, ValueId,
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
        let equal = predicate == Comparison::Equal;
        let invert = predicate == Comparison::LessOrEqual;
        let done = self.label();
        let (mut left_register, mut right_register) = (Value(left), Value(right));

        if let [
            ClosedScalarType::Integer(left_type),
            ClosedScalarType::Integer(right_type),
        ] = types
        {
            let left_signed = left_type.as_checking().sign() == IntegerSign::Signed;
            let right_signed = right_type.as_checking().sign() == IntegerSign::Signed;
            if left_signed != right_signed {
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
            Instruction::JumpEqual(left_register, right_register, done)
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
        op: BitwiseOp,
        integer: IntegerType,
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let bits = width(integer)?;
        if bits == 128 {
            return self.wide_bitwise(op, result, left, right);
        }
        // Canonically sign- or zero-extended narrow operands already agree
        // on all upper bits, so 64-bit bitwise AND/OR/XOR preserves extension.
        self.bitwise_regs(op, Value(result), Value(left), Value(right));
        Ok(())
    }

    pub(super) fn bitwise_regs(
        &mut self,
        op: BitwiseOp,
        destination: Register,
        left: Register,
        right: Register,
    ) {
        let loop_head = self.label();
        let left_is_zero = self.label();
        let right_is_zero = self.label();
        let skip_set = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Mov(SCRATCH, left),
            Instruction::Mov(RIGHT_SCRATCH, right),
            Instruction::Imm(TEMP1, 0),
            Instruction::Imm(TEMP2, 64),
            Instruction::Imm(TEMP3, 0),
            Instruction::Imm(TEMP4, 1),
            Instruction::Label(loop_head),
            Instruction::JumpZero(TEMP2, done),
            Instruction::Add(TEMP1, TEMP1),
            // Extract bit 63 of SCRATCH into AUXILIARY (0 or 1).
            Instruction::Imm(AUXILIARY, 0),
            Instruction::JumpLess(TEMP3, SCRATCH, left_is_zero),
            Instruction::JumpEqual(SCRATCH, TEMP3, left_is_zero),
            Instruction::Imm(AUXILIARY, 1),
            Instruction::Label(left_is_zero),
            // Extract bit 63 of RIGHT_SCRATCH into TEMP5 (0 or 1).
            Instruction::Imm(TEMP5, 0),
            Instruction::JumpLess(TEMP3, RIGHT_SCRATCH, right_is_zero),
            Instruction::JumpEqual(RIGHT_SCRATCH, TEMP3, right_is_zero),
            Instruction::Imm(TEMP5, 1),
            Instruction::Label(right_is_zero),
            // Advance both inputs left by 1 bit.
            Instruction::Add(SCRATCH, SCRATCH),
            Instruction::Add(RIGHT_SCRATCH, RIGHT_SCRATCH),
        ]);
        match op {
            BitwiseOp::And => {
                self.code.extend([
                    Instruction::Mul(AUXILIARY, TEMP5),
                    Instruction::Add(TEMP1, AUXILIARY),
                ]);
            }
            BitwiseOp::Or => {
                self.code.extend([
                    Instruction::Add(AUXILIARY, TEMP5),
                    Instruction::JumpZero(AUXILIARY, skip_set),
                    Instruction::Add(TEMP1, TEMP4),
                    Instruction::Label(skip_set),
                ]);
            }
            BitwiseOp::Xor => {
                self.code.extend([
                    Instruction::JumpEqual(AUXILIARY, TEMP5, skip_set),
                    Instruction::Add(TEMP1, TEMP4),
                    Instruction::Label(skip_set),
                ]);
            }
        }
        self.code.extend([
            Instruction::Sub(TEMP2, TEMP4),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
            Instruction::Mov(destination, TEMP1),
        ]);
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
        let big_divisor = self.label();
        let big_dividend = self.label();
        let no_carry = self.label();
        let lt_divisor = self.label();
        let trap = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::Imm(TEMP1, 0),
            Instruction::JumpZero(RIGHT_SCRATCH, trap),
            Instruction::JumpLess(RIGHT_SCRATCH, TEMP1, big_divisor),
            Instruction::JumpLess(SCRATCH, TEMP1, big_dividend),
            // Fast path: 0 <= n < 2^63 and 1 <= d < 2^63.
            if is_rem {
                Instruction::Mod(SCRATCH, RIGHT_SCRATCH)
            } else {
                Instruction::Div(SCRATCH, RIGHT_SCRATCH)
            },
            Instruction::Jump(done),
            // n >= 2^63, 1 <= d < 2^63: split n = 2 * half_n + lsb where half_n = n >> 1.
            Instruction::Label(big_dividend),
            Instruction::Imm(AUXILIARY, 1u64 << 63),
            Instruction::Mov(TEMP2, SCRATCH),
            Instruction::Add(TEMP2, AUXILIARY),
            Instruction::Imm(TEMP3, 2),
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Mod(TEMP4, TEMP3),
            Instruction::Div(TEMP2, TEMP3),
            Instruction::Imm(AUXILIARY, 1u64 << 62),
            Instruction::Add(TEMP2, AUXILIARY),
            Instruction::Mov(SCRATCH, TEMP2),
            Instruction::Div(SCRATCH, RIGHT_SCRATCH),
            Instruction::Add(SCRATCH, SCRATCH),
            Instruction::Mod(TEMP2, RIGHT_SCRATCH),
            Instruction::Mov(TEMP3, RIGHT_SCRATCH),
            Instruction::Sub(TEMP3, TEMP2),
            Instruction::Add(TEMP2, TEMP4),
            Instruction::JumpLess(TEMP2, TEMP3, no_carry),
        ]);
        if is_rem {
            self.code.extend([
                Instruction::Sub(TEMP2, TEMP3),
                Instruction::Mov(SCRATCH, TEMP2),
            ]);
        } else {
            self.code.extend([
                Instruction::Imm(AUXILIARY, 1),
                Instruction::Add(SCRATCH, AUXILIARY),
            ]);
        }
        self.code
            .extend([Instruction::Jump(done), Instruction::Label(no_carry)]);
        if is_rem {
            self.code.extend([
                Instruction::Mov(AUXILIARY, RIGHT_SCRATCH),
                Instruction::Sub(AUXILIARY, TEMP3),
                Instruction::Add(TEMP2, AUXILIARY),
                Instruction::Mov(SCRATCH, TEMP2),
            ]);
        }
        self.code.extend([
            Instruction::Jump(done),
            // d >= 2^63: quotient is 0 if n < d (unsigned), else 1.
            Instruction::Label(big_divisor),
            Instruction::Imm(AUXILIARY, u64::MAX),
            Instruction::JumpLess(AUXILIARY, SCRATCH, lt_divisor),
            Instruction::JumpLess(SCRATCH, RIGHT_SCRATCH, lt_divisor),
            if is_rem {
                Instruction::Sub(SCRATCH, RIGHT_SCRATCH)
            } else {
                Instruction::Imm(SCRATCH, 1)
            },
            Instruction::Jump(done),
            Instruction::Label(lt_divisor),
        ]);
        if !is_rem {
            self.code.push(Instruction::Imm(SCRATCH, 0));
        }
        self.code.extend([
            Instruction::Jump(done),
            Instruction::Label(trap),
            Instruction::Trap,
            Instruction::Label(done),
        ]);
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
        self.code.push(Instruction::Mov(SCRATCH, Value(operand)));
        match operation {
            ScalarBitOperation::LeadingZeros => {
                // Align the declared width's MSB to bit 63, then count zero bits.
                let pad = 64 - u64::from(bits);
                if pad > 0 {
                    self.code.push(Instruction::Imm(RIGHT_SCRATCH, pad));
                    self.shift_left_loop();
                }
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(TEMP1, 0),
                    Instruction::Imm(TEMP2, u64::from(bits)),
                    Instruction::Imm(TEMP3, 0),
                    Instruction::Imm(TEMP4, 1),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(TEMP2, done),
                    Instruction::JumpLess(SCRATCH, TEMP3, done),
                    Instruction::Add(TEMP1, TEMP4),
                    Instruction::Add(SCRATCH, SCRATCH),
                    Instruction::Sub(TEMP2, TEMP4),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                    Instruction::Mov(SCRATCH, TEMP1),
                ]);
            }
            ScalarBitOperation::TrailingZeros => {
                let is_zero = self.label();
                let loop_head = self.label();
                let nonneg = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(SCRATCH, is_zero),
                    Instruction::Imm(TEMP1, 0),
                    Instruction::Imm(TEMP2, 2),
                    Instruction::Imm(TEMP3, 0),
                    Instruction::Imm(TEMP4, 1),
                    Instruction::Label(loop_head),
                    Instruction::JumpLess(SCRATCH, TEMP3, nonneg),
                    // Nonnegative SCRATCH: check LSB via MOD 2, shift right via DIV 2.
                    Instruction::Mov(AUXILIARY, SCRATCH),
                    Instruction::Mod(AUXILIARY, TEMP2),
                    Instruction::JumpEqual(AUXILIARY, TEMP4, done),
                    Instruction::Div(SCRATCH, TEMP2),
                    Instruction::Add(TEMP1, TEMP4),
                    Instruction::Jump(loop_head),
                    // Bit 63 set: t = SCRATCH + 2^63 has same parity; SCRATCH >> 1 = t / 2 + 2^62.
                    Instruction::Label(nonneg),
                    Instruction::Imm(AUXILIARY, 1u64 << 63),
                    Instruction::Add(SCRATCH, AUXILIARY),
                    Instruction::Mov(AUXILIARY, SCRATCH),
                    Instruction::Mod(AUXILIARY, TEMP2),
                    Instruction::JumpEqual(AUXILIARY, TEMP4, done),
                    Instruction::Div(SCRATCH, TEMP2),
                    Instruction::Imm(AUXILIARY, 1u64 << 62),
                    Instruction::Add(SCRATCH, AUXILIARY),
                    Instruction::Add(TEMP1, TEMP4),
                    Instruction::Jump(loop_head),
                    Instruction::Label(is_zero),
                    Instruction::Imm(TEMP1, u64::from(bits)),
                    Instruction::Label(done),
                    Instruction::Mov(SCRATCH, TEMP1),
                ]);
            }
            ScalarBitOperation::SwapBytes => {
                if !matches!(bits, 8 | 16 | 32 | 64) {
                    return Err(format!(
                        "Alpha SwapBytes requires 8, 16, 32, or 64 bits, got {bits}"
                    ));
                }
                let n_bytes = u64::from(bits / 8);
                let loop_head = self.label();
                let high_bit = self.label();
                let next_byte = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(TEMP1, 0),
                    Instruction::Imm(TEMP2, n_bytes),
                    Instruction::Imm(TEMP3, 256),
                    Instruction::Imm(TEMP4, 1),
                    Instruction::Imm(TEMP5, 0),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(TEMP2, done),
                    Instruction::JumpLess(SCRATCH, TEMP5, high_bit),
                    // Nonnegative SCRATCH: low byte = SCRATCH % 256, SCRATCH /= 256.
                    Instruction::Mov(AUXILIARY, SCRATCH),
                    Instruction::Mod(AUXILIARY, TEMP3),
                    Instruction::Div(SCRATCH, TEMP3),
                    Instruction::Jump(next_byte),
                    // Bit 63 set: t = SCRATCH + 2^63 has same mod 256; SCRATCH >> 8 = t / 256 + 2^55.
                    Instruction::Label(high_bit),
                    Instruction::Imm(AUXILIARY, 1u64 << 63),
                    Instruction::Add(SCRATCH, AUXILIARY),
                    Instruction::Mov(AUXILIARY, SCRATCH),
                    Instruction::Mod(AUXILIARY, TEMP3),
                    Instruction::Div(SCRATCH, TEMP3),
                    Instruction::Imm(RIGHT_SCRATCH, 1u64 << 55),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Label(next_byte),
                    Instruction::Mul(TEMP1, TEMP3),
                    Instruction::Add(TEMP1, AUXILIARY),
                    Instruction::Sub(TEMP2, TEMP4),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                    Instruction::Mov(SCRATCH, TEMP1),
                ]);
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

    fn shift_left_loop(&mut self) {
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(TEMP1, 1),
            Instruction::Label(loop_head),
            Instruction::JumpZero(RIGHT_SCRATCH, done),
            Instruction::Add(SCRATCH, SCRATCH),
            Instruction::Sub(RIGHT_SCRATCH, TEMP1),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
    }

    fn shift_right_loop(&mut self, signed: bool) {
        let loop_head = self.label();
        let done = self.label();
        if signed {
            let nonneg = self.label();
            let neg_loop = self.label();
            let neg_done = self.label();
            self.code.extend([
                Instruction::Imm(TEMP1, 1),
                Instruction::Imm(TEMP2, 2),
                Instruction::Imm(TEMP3, 0),
                Instruction::JumpLess(SCRATCH, TEMP3, neg_loop),
                Instruction::Label(nonneg),
                Instruction::JumpZero(RIGHT_SCRATCH, done),
                Instruction::Div(SCRATCH, TEMP2),
                Instruction::Sub(RIGHT_SCRATCH, TEMP1),
                Instruction::Jump(nonneg),
                // Alpha's `Div` truncates toward zero, so for negative inputs
                // we invert via `-1 - x`, divide by 2, and invert back to get
                // arithmetic shift-right (floor toward -infinity).
                Instruction::Label(neg_loop),
                Instruction::Imm(AUXILIARY, u64::MAX),
                Instruction::Sub(AUXILIARY, SCRATCH),
                Instruction::Mov(SCRATCH, AUXILIARY),
                Instruction::Label(loop_head),
                Instruction::JumpZero(RIGHT_SCRATCH, neg_done),
                Instruction::Div(SCRATCH, TEMP2),
                Instruction::Sub(RIGHT_SCRATCH, TEMP1),
                Instruction::Jump(loop_head),
                Instruction::Label(neg_done),
                Instruction::Imm(AUXILIARY, u64::MAX),
                Instruction::Sub(AUXILIARY, SCRATCH),
                Instruction::Mov(SCRATCH, AUXILIARY),
                Instruction::Label(done),
            ]);
        } else {
            let rest = self.label();
            self.code.extend([
                Instruction::JumpZero(RIGHT_SCRATCH, done),
                Instruction::Imm(TEMP1, 1),
                Instruction::Imm(TEMP2, 2),
                Instruction::Imm(TEMP3, u64::MAX),
                Instruction::JumpLess(TEMP3, SCRATCH, rest),
                Instruction::Imm(AUXILIARY, 1u64 << 63),
                Instruction::Add(SCRATCH, AUXILIARY),
                Instruction::Div(SCRATCH, TEMP2),
                Instruction::Imm(AUXILIARY, 1u64 << 62),
                Instruction::Add(SCRATCH, AUXILIARY),
                Instruction::Sub(RIGHT_SCRATCH, TEMP1),
                Instruction::Label(rest),
                Instruction::JumpZero(RIGHT_SCRATCH, done),
                Instruction::Div(SCRATCH, TEMP2),
                Instruction::Sub(RIGHT_SCRATCH, TEMP1),
                Instruction::Jump(rest),
                Instruction::Label(done),
            ]);
        }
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
