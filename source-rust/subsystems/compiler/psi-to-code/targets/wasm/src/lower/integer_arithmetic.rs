//! Lower integer overflow policies on normalized Wasm locals. The same
//! unsigned distance test serves trapping and saturating arithmetic at
//! every width, including i64 products whose magnitude exceeds a word.

use abstract_operations::{IntegerArithmeticOperator as Op, IntegerOverflowPolicy as Policy};
use diagnostics::Diagnostic;
use semantic_vocabulary::{IntegerSign, IntegerType};

use super::scalar::{emit_trap_if_true, integer_bit_width, integer_to_val_type};
use crate::wasm::codec::{Instruction, ValType};

pub(super) struct Arithmetic {
    op: Op,
    left: u32,
    right: u32,
    signed: bool,
    small: bool,
    low: i64,
    high: i64,
}

impl Arithmetic {
    pub(super) fn new(
        op: Op,
        ty: IntegerType,
        memory64: bool,
        left: u32,
        right: u32,
    ) -> Result<Self, Vec<Diagnostic>> {
        let bits = integer_bit_width(ty, memory64);
        if !(1..=64).contains(&bits) || (!ty.is_address() && ty.bits().is_none()) {
            return Err(vec![Diagnostic::error(
                "Wasm integer arithmetic requires a closed width of 1 through 64 bits",
            )]);
        }
        let signed = ty.sign() == IntegerSign::Signed;
        let top = 1_u64 << (bits - 1);
        let (low, high) = if signed {
            (top.wrapping_neg() as i64, (top - 1) as i64)
        } else {
            (0, ((top - 1) | top) as i64)
        };
        Ok(Self {
            op,
            left,
            right,
            signed,
            small: integer_to_val_type(ty, memory64) == ValType::I32,
            low,
            high,
        })
    }

    fn load(&self, local: u32, out: &mut Vec<Instruction>) {
        out.push(Instruction::LocalGet(local));
        if self.small {
            out.push(if self.signed {
                Instruction::I64ExtendI32S
            } else {
                Instruction::I64ExtendI32U
            });
        }
    }

    // A negative right operand reverses addition or subtraction. A
    // product's sign comes from both inputs.
    fn toward_min(&self, out: &mut Vec<Instruction>) {
        use Instruction::*;
        self.load(self.right, out);
        if self.op == Op::Multiply {
            self.load(self.left, out);
            out.push(I64Xor);
        }
        out.extend([I64Const(0), I64LtS]);
        if self.op == Op::Subtract {
            out.push(I32Eqz);
        }
    }

    fn endpoint(&self, absolute: bool, out: &mut Vec<Instruction>) {
        use Instruction::*;
        if self.signed {
            let low = if absolute {
                self.low.wrapping_neg()
            } else {
                self.low
            };
            out.extend([I64Const(low), I64Const(self.high)]);
            self.toward_min(out);
            out.push(Select);
        } else {
            out.push(I64Const(if self.op == Op::Subtract {
                0
            } else {
                self.high
            }));
        }
    }

    fn magnitude(&self, local: u32, out: &mut Vec<Instruction>) {
        use Instruction::*;
        if self.signed {
            out.push(I64Const(0));
            self.load(local, out);
            out.push(I64Sub);
            self.load(local, out);
            self.load(local, out);
            out.extend([I64Const(0), I64LtS, Select]);
        } else {
            self.load(local, out);
        }
    }

    fn overflow(&self, out: &mut Vec<Instruction>) {
        use Instruction::*;
        match self.op {
            Op::Multiply => {
                // A zero multiplier gives a representable product. Use
                // one as the divisor only in the overflow comparison.
                self.endpoint(true, out);
                out.push(I64Const(1));
                self.magnitude(self.left, out);
                self.load(self.left, out);
                out.extend([I64Eqz, Select, I64DivU]);
            }
            Op::Subtract if !self.signed => self.load(self.left, out),
            Op::Add | Op::Subtract => {
                if self.signed {
                    self.load(self.left, out);
                    out.extend([I64Const(self.low), I64Sub]);
                }
                out.push(I64Const(self.high));
                self.load(self.left, out);
                out.push(I64Sub);
                if self.signed {
                    self.toward_min(out);
                    out.push(Select);
                }
            }
            Op::Divide | Op::Remainder => {
                self.load(self.left, out);
                out.extend([I64Const(self.low), I64Eq]);
                self.load(self.right, out);
                out.extend([I64Const(-1), I64Eq, I32And]);
                return;
            }
        }
        self.magnitude(self.right, out);
        out.push(I64LtU);
    }

    // Wasm signed division traps on MIN / -1 before any clamp can
    // run. For that pair alone select -MAX / -1 or MIN / 1 instead.
    fn divisor_pair(&self, saturate: bool, out: &mut Vec<Instruction>) {
        use Instruction::*;
        if saturate {
            out.push(I64Const(-self.high));
            self.load(self.left, out);
        } else {
            self.load(self.left, out);
            out.push(I64Const(1));
            self.load(self.right, out);
        }
        self.overflow(out);
        out.push(Select);
        if saturate {
            self.load(self.right, out);
        }
    }

    pub(super) fn emit_trapping(&self, out: &mut Vec<Instruction>) {
        // The trapping policy also traps on MIN % -1. Wasm rem_s
        // itself defines this case and would silently return zero.
        if self.op == Op::Remainder && self.signed {
            self.overflow(out);
            emit_trap_if_true(out);
        }
        self.emit(Policy::Exact, out);
    }

    pub(super) fn emit(&self, policy: Policy, out: &mut Vec<Instruction>) {
        use Instruction::*;
        let division = matches!(self.op, Op::Divide | Op::Remainder);
        let clamp = policy == Policy::Saturating && !division;
        // Keep the existing checked execution of exact operations. The
        // mathematical remainder of MIN and -1 is zero.
        if policy == Policy::Exact && (!division || (self.signed && self.op == Op::Divide)) {
            self.overflow(out);
            emit_trap_if_true(out);
        }
        if clamp {
            self.endpoint(false, out);
        }
        let wide = !self.small || clamp || division;
        if self.signed && self.op == Op::Divide && policy != Policy::Exact {
            self.divisor_pair(policy == Policy::Saturating, out);
        } else if wide {
            self.load(self.left, out);
            self.load(self.right, out);
        } else {
            out.extend([LocalGet(self.left), LocalGet(self.right)]);
        }
        out.push(match self.op {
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
            self.overflow(out);
            out.push(Select);
        }
        if wide && self.small {
            out.push(I32WrapI64);
        }
    }
}
