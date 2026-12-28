// Lowers exact, trapping, wrapping, and saturating integer arithmetic on normalized Wasm locals using a unified unsigned-distance overflow test.

use abstract_operations::{IntegerArithmeticOperator as Op, IntegerOverflowPolicy as Policy};
use diagnostics::Diagnostic;
use semantic_vocabulary::{IntegerSign, IntegerType};

use super::scalar::{checked_width, emit_trap_if_true, integer_to_val_type};
use crate::wasm::codec::{Instruction, ValType};

pub(super) struct Arithmetic {
    operator: Op,
    left: u32,  // Normalized Wasm local holding left operand.
    right: u32, // Normalized Wasm local holding right operand.
    signed: bool,
    small: bool, // True when the Wasm carrier is `i32` (widths <= 32) and must extend to `i64` for wide checks.
    low: i64,    // Minimum representable value for `ty` (0 for unsigned).
    high: i64,   // Maximum representable value for `ty` (bit-cast to i64 for u64).
}

impl Arithmetic {
    pub(super) fn new(
        operator: Op,
        value_type: IntegerType,
        memory64: bool,
        left: u32,
        right: u32,
    ) -> Result<Self, Vec<Diagnostic>> {
        let bits = checked_width(value_type, memory64)?;
        let signed = value_type.sign() == IntegerSign::Signed;
        let top = 1_u64 << (bits - 1);
        let (low, high) = if signed {
            (top.wrapping_neg() as i64, (top - 1) as i64)
        } else {
            (0, ((top - 1) | top) as i64)
        };
        Ok(Self {
            operator,
            left,
            right,
            signed,
            small: integer_to_val_type(value_type, memory64) == ValType::I32,
            low,
            high,
        })
    }

    fn load(&self, local: u32, output_instructions: &mut Vec<Instruction>) {
        output_instructions.push(Instruction::LocalGet(local));
        if self.small {
            output_instructions.push(if self.signed {
                Instruction::I64ExtendI32S
            } else {
                Instruction::I64ExtendI32U
            });
        }
    }

    // A negative right operand reverses addition or subtraction. A
    // product's sign comes from both inputs.
    fn toward_min(&self, output_instructions: &mut Vec<Instruction>) {
        use Instruction::*;
        self.load(self.right, output_instructions);
        if self.operator == Op::Multiply {
            self.load(self.left, output_instructions);
            output_instructions.push(I64Xor);
        }
        output_instructions.extend([I64Const(0), I64LtS]);
        if self.operator == Op::Subtract {
            output_instructions.push(I32Eqz);
        }
    }

    fn endpoint(&self, absolute: bool, output_instructions: &mut Vec<Instruction>) {
        use Instruction::*;
        if self.signed {
            let low = if absolute {
                self.low.wrapping_neg()
            } else {
                self.low
            };
            output_instructions.extend([I64Const(low), I64Const(self.high)]);
            self.toward_min(output_instructions);
            output_instructions.push(Select);
        } else {
            output_instructions.push(I64Const(if self.operator == Op::Subtract {
                0
            } else {
                self.high
            }));
        }
    }

    fn magnitude(&self, local: u32, output_instructions: &mut Vec<Instruction>) {
        use Instruction::*;
        if self.signed {
            output_instructions.push(I64Const(0));
            self.load(local, output_instructions);
            output_instructions.push(I64Sub);
            self.load(local, output_instructions);
            self.load(local, output_instructions);
            output_instructions.extend([I64Const(0), I64LtS, Select]);
        } else {
            self.load(local, output_instructions);
        }
    }

    fn overflow(&self, output_instructions: &mut Vec<Instruction>) {
        use Instruction::*;
        match self.operator {
            Op::Multiply => {
                // A zero multiplier gives a representable product. Use
                // one as the divisor only in the overflow comparison.
                self.endpoint(true, output_instructions);
                output_instructions.push(I64Const(1));
                self.magnitude(self.left, output_instructions);
                self.load(self.left, output_instructions);
                output_instructions.extend([I64Eqz, Select, I64DivU]);
            }
            Op::Subtract if !self.signed => self.load(self.left, output_instructions),
            Op::Add | Op::Subtract => {
                if self.signed {
                    self.load(self.left, output_instructions);
                    output_instructions.extend([I64Const(self.low), I64Sub]);
                }
                output_instructions.push(I64Const(self.high));
                self.load(self.left, output_instructions);
                output_instructions.push(I64Sub);
                if self.signed {
                    self.toward_min(output_instructions);
                    output_instructions.push(Select);
                }
            }
            Op::Divide | Op::Remainder => {
                self.load(self.left, output_instructions);
                output_instructions.extend([I64Const(self.low), I64Eq]);
                self.load(self.right, output_instructions);
                output_instructions.extend([I64Const(-1), I64Eq, I32And]);
                return;
            }
        }
        self.magnitude(self.right, output_instructions);
        output_instructions.push(I64LtU);
    }

    // Wasm signed division traps on MIN / -1 before any clamp can
    // run. For that pair alone select -MAX / -1 or MIN / 1 instead.
    fn divisor_pair(&self, saturate: bool, output_instructions: &mut Vec<Instruction>) {
        use Instruction::*;
        if saturate {
            output_instructions.push(I64Const(-self.high));
            self.load(self.left, output_instructions);
        } else {
            self.load(self.left, output_instructions);
            output_instructions.push(I64Const(1));
            self.load(self.right, output_instructions);
        }
        self.overflow(output_instructions);
        output_instructions.push(Select);
        if saturate {
            self.load(self.right, output_instructions);
        }
    }

    pub(super) fn emit_trapping(&self, output_instructions: &mut Vec<Instruction>) {
        // Unproved trapping arithmetic (`+!`, `-!`, `*!`, `/!`, `%!`): always
        // enforce runtime overflow traps, including signed `MIN % -1` where
        // Wasm `rem_s` would otherwise silently return zero.
        let division = matches!(self.operator, Op::Divide | Op::Remainder);
        if !division || self.signed {
            self.overflow(output_instructions);
            emit_trap_if_true(output_instructions);
        }
        self.emit_unchecked(output_instructions);
    }

    pub(super) fn emit(&self, policy: Policy, output_instructions: &mut Vec<Instruction>) {
        use Instruction::*;
        if policy == Policy::Exact {
            // Proved exact arithmetic carries a checked obligation in an
            // authorized Terminal Psi artifact; trust the proof and emit
            // native-width Wasm instructions directly, matching x86_64/arm64.
            self.emit_unchecked(output_instructions);
            return;
        }
        let division = matches!(self.operator, Op::Divide | Op::Remainder);
        let clamp = policy == Policy::Saturating && !division;
        if clamp {
            self.endpoint(false, output_instructions);
        }
        let wide = !self.small || clamp || division;
        if self.signed && self.operator == Op::Divide {
            self.divisor_pair(policy == Policy::Saturating, output_instructions);
        } else if wide {
            self.load(self.left, output_instructions);
            self.load(self.right, output_instructions);
        } else {
            output_instructions.extend([LocalGet(self.left), LocalGet(self.right)]);
        }
        output_instructions.push(match self.operator {
            Op::Add if !wide => I32Add,
            Op::Subtract if !wide => I32Sub,
            Op::Multiply if !wide => I32Mul,
            Op::Add => I64Add,
            Op::Subtract => I64Sub,
            Op::Multiply => I64Mul,
            Op::Divide if self.signed => I64DivS,
            Op::Divide => I64DivU,
            Op::Remainder if self.signed => I64RemS,
            Op::Remainder => I64RemU,
        });
        if clamp {
            self.overflow(output_instructions);
            output_instructions.push(Select);
        }
        if wide && self.small {
            output_instructions.push(I32WrapI64);
        }
    }

    fn emit_unchecked(&self, output_instructions: &mut Vec<Instruction>) {
        use Instruction::*;
        output_instructions.extend([LocalGet(self.left), LocalGet(self.right)]);
        output_instructions.push(match (self.small, self.operator, self.signed) {
            (true, Op::Add, _) => I32Add,
            (true, Op::Subtract, _) => I32Sub,
            (true, Op::Multiply, _) => I32Mul,
            (true, Op::Divide, true) => I32DivS,
            (true, Op::Divide, false) => I32DivU,
            (true, Op::Remainder, true) => I32RemS,
            (true, Op::Remainder, false) => I32RemU,
            (false, Op::Add, _) => I64Add,
            (false, Op::Subtract, _) => I64Sub,
            (false, Op::Multiply, _) => I64Mul,
            (false, Op::Divide, true) => I64DivS,
            (false, Op::Divide, false) => I64DivU,
            (false, Op::Remainder, true) => I64RemS,
            (false, Op::Remainder, false) => I64RemU,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_policy_emits_direct_native_width_ops_while_trapping_still_checks() {
        let i32_type = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let i64_type = IntegerType::new(IntegerSign::Signed, 64).unwrap();

        let mut exact_mul = Vec::new();
        Arithmetic::new(Op::Multiply, i32_type, false, 0, 1)
            .unwrap()
            .emit(Policy::Exact, &mut exact_mul);
        assert_eq!(
            exact_mul,
            vec![
                Instruction::LocalGet(0),
                Instruction::LocalGet(1),
                Instruction::I32Mul,
            ]
        );

        let mut exact_div = Vec::new();
        Arithmetic::new(Op::Divide, i32_type, false, 0, 1)
            .unwrap()
            .emit(Policy::Exact, &mut exact_div);
        assert_eq!(
            exact_div,
            vec![
                Instruction::LocalGet(0),
                Instruction::LocalGet(1),
                Instruction::I32DivS,
            ]
        );

        let mut exact_mul_i64 = Vec::new();
        Arithmetic::new(Op::Multiply, i64_type, false, 0, 1)
            .unwrap()
            .emit(Policy::Exact, &mut exact_mul_i64);
        assert_eq!(
            exact_mul_i64,
            vec![
                Instruction::LocalGet(0),
                Instruction::LocalGet(1),
                Instruction::I64Mul,
            ]
        );

        let mut trapping_mul = Vec::new();
        Arithmetic::new(Op::Multiply, i32_type, false, 0, 1)
            .unwrap()
            .emit_trapping(&mut trapping_mul);
        assert!(trapping_mul.contains(&Instruction::Unreachable));
    }
}
