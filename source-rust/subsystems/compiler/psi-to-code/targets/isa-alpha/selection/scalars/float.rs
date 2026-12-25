// Software IEEE 754 binary32 and binary64 arithmetic, comparisons,
// classification, and integer/format conversions for Alpha, which has no
// hardware FPU or bitwise shift instructions.

use target_vocabulary::IeeeFloatRoundingDirection;

use super::{Fixed, Register};

#[path = "float/arithmetic.rs"]
mod arithmetic;
#[path = "float/compare_and_classify.rs"]
mod compare_and_classify;
#[path = "float/conversions.rs"]
mod conversions;
#[path = "float/dispatch.rs"]
mod dispatch;
#[path = "float/fma.rs"]
mod fma;

// Scratch registers outside Alpha's allocatable window (`R16..R31`) and
// parallel-copy staging bank (`R128..R255`), used for exact software FMA.
const FMA_SC: Register = Fixed(32);
const FMA_ABSC: Register = Fixed(33);
const FMA_EC: Register = Fixed(34);
const FMA_PLO: Register = Fixed(35);
const FMA_CLO: Register = Fixed(36);
const FMA_SP: Register = Fixed(37);
const FMA_PHI: Register = Fixed(38);
const FMA_EP: Register = Fixed(39);
// Dedicated single-definition output/intermediate registers so every selected
// float operation defines `Value(destination)` exactly once for live-range SSA.
const FLOAT_OUT: Register = Fixed(43);
const FLOAT_TMP: Register = Fixed(44);

#[derive(Clone, Copy, PartialEq, Eq)]
enum AlphaRounding {
    NearestEven,
    TowardZero,
    TowardPositive,
    TowardNegative,
}

impl From<IeeeFloatRoundingDirection> for AlphaRounding {
    fn from(direction: IeeeFloatRoundingDirection) -> Self {
        match direction {
            IeeeFloatRoundingDirection::TowardZero => Self::TowardZero,
            IeeeFloatRoundingDirection::TowardPositive => Self::TowardPositive,
            IeeeFloatRoundingDirection::TowardNegative => Self::TowardNegative,
        }
    }
}
