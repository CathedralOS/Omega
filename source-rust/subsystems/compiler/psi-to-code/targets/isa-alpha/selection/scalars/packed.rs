// Software scalar fallbacks for 128-bit `PackedInteger` operations on Alpha,
// matching the Terminal Psi interpreter's bit-exact lane semantics.

use super::{FIRST_STAGING, Fixed, Register};

#[path = "packed/float_ops.rs"]
mod float_ops;
#[path = "packed/integer_binary.rs"]
mod integer_binary;
#[path = "packed/integer_ternary.rs"]
mod integer_ternary;
#[path = "packed/integer_unary.rs"]
mod integer_unary;
#[path = "packed/lane_ops.rs"]
mod lane_ops;
#[path = "packed/shuffles_and_widen.rs"]
mod shuffles_and_widen;

const P0: Register = Fixed(FIRST_STAGING);
const P1: Register = Fixed(FIRST_STAGING + 1);
const P2: Register = Fixed(FIRST_STAGING + 2);
const P3: Register = Fixed(FIRST_STAGING + 3);
const P4: Register = Fixed(FIRST_STAGING + 4);
const P5: Register = Fixed(FIRST_STAGING + 5);
const P6: Register = Fixed(FIRST_STAGING + 6);
const P7: Register = Fixed(FIRST_STAGING + 7);
const P8: Register = Fixed(FIRST_STAGING + 8);
const P9: Register = Fixed(FIRST_STAGING + 9);

#[derive(Clone, Copy)]
enum PackedLaneBinOp {
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    SaturatingAdd,
    SaturatingSub,
    Min,
    Max,
    CmpEq,
    CmpGt,
    CmpGe,
    AbsDiff,
    Avg,
    MulHigh,
    MulHighRoundScale,
    SubHalving,
}

#[derive(Clone, Copy)]
enum PackedLaneUnaryOp {
    Abs,
    ShiftLeft(u8),
    ShiftRightLogical(u8),
    ShiftRightArithmetic(u8),
}

#[derive(Clone, Copy)]
enum PackedLaneReduceOp {
    Add,
    Min,
    Max,
}
