// Builds 8-instruction AVX/AVX2 sequences for IEEE `minNum`/`maxNum` (with
// `-0.0 < +0.0`) across `f32x4`, `f64x2`, and `f32x8` lanes.

use super::Insn;

pub(super) const MINMAX_LEN: usize = 8;

#[derive(Clone, Copy)]
pub(super) enum FloatLanes {
    F32x4,
    F64x2,
    F32x8,
}

/// IEEE minNum/maxNum with -0.0 ordered below +0.0. Inputs are registers 0 and 1,
/// scratch is 0..=3, and the destination may alias any of them.
///
/// x86 returns the second operand on ties and unordered comparisons. Compute
/// both orders and test the original inputs for NaNs in parallel. For numeric
/// inputs the two results agree except for opposite zeros, where OR chooses
/// -0.0 for min and AND chooses +0.0 for max.
///
/// If a is NaN, neutralize the result ending in a. If only b is NaN, neutralize
/// the result ending in b. This keeps b's bits when both are NaNs, as before.
/// The neutral value is all zero bits for OR and all one bits for AND.
pub(super) fn float_minmax_num_insns(
    is_max: bool,
    lanes: FloatLanes,
    destination: u8,
) -> [Insn; MINMAX_LEN] {
    use FloatLanes::*;
    let extremum = |destination_reg, left_reg, right_reg| match (lanes, is_max) {
        (F32x4, false) => Insn::Vminps {
            destination_xmm: destination_reg,
            left_xmm: left_reg,
            right_xmm: right_reg,
        },
        (F32x4, true) => Insn::Vmaxps {
            destination_xmm: destination_reg,
            left_xmm: left_reg,
            right_xmm: right_reg,
        },
        (F64x2, false) => Insn::Vminpd {
            destination_xmm: destination_reg,
            left_xmm: left_reg,
            right_xmm: right_reg,
        },
        (F64x2, true) => Insn::Vmaxpd {
            destination_xmm: destination_reg,
            left_xmm: left_reg,
            right_xmm: right_reg,
        },
        (F32x8, false) => Insn::VminpsYmm {
            destination_ymm: destination_reg,
            left_ymm: left_reg,
            right_ymm: right_reg,
        },
        (F32x8, true) => Insn::VmaxpsYmm {
            destination_ymm: destination_reg,
            left_ymm: left_reg,
            right_ymm: right_reg,
        },
    };
    const UNORD_Q: u8 = 3;
    let nan_mask = |value_reg| match lanes {
        F32x4 => Insn::Vcmpps {
            destination_xmm: value_reg,
            left_xmm: value_reg,
            right_xmm: value_reg,
            predicate: UNORD_Q,
        },
        F64x2 => Insn::Vcmppd {
            destination_xmm: value_reg,
            left_xmm: value_reg,
            right_xmm: value_reg,
            predicate: UNORD_Q,
        },
        F32x8 => Insn::VcmppsYmm {
            destination_ymm: value_reg,
            left_ymm: value_reg,
            right_ymm: value_reg,
            predicate: UNORD_Q,
        },
    };
    let and_not = |destination_reg, left_reg, right_reg| match lanes {
        F32x8 => Insn::VpandnYmm {
            destination_ymm: destination_reg,
            left_ymm: left_reg,
            right_ymm: right_reg,
        },
        F32x4 | F64x2 => Insn::Vpandn {
            destination_xmm: destination_reg,
            left_xmm: left_reg,
            right_xmm: right_reg,
        },
    };
    let or = |destination_reg, left_reg, right_reg| match lanes {
        F32x8 => Insn::VporYmm {
            destination_ymm: destination_reg,
            left_ymm: left_reg,
            right_ymm: right_reg,
        },
        F32x4 | F64x2 => Insn::Vpor {
            destination_xmm: destination_reg,
            left_xmm: left_reg,
            right_xmm: right_reg,
        },
    };
    let neutralize = |reg, mask| {
        if is_max {
            or(reg, mask, reg)
        } else {
            and_not(reg, mask, reg)
        }
    };
    let merge = match (lanes, is_max) {
        (_, false) => or(destination, 2, 3),
        (F32x8, true) => Insn::VpandYmm {
            destination_ymm: destination,
            left_ymm: 2,
            right_ymm: 3,
        },
        (_, true) => Insn::Vpand {
            destination_xmm: destination,
            left_xmm: 2,
            right_xmm: 3,
        },
    };
    [
        extremum(2, 0, 1),
        extremum(3, 1, 0),
        nan_mask(0),
        nan_mask(1),
        and_not(1, 0, 1), // only b is NaN
        neutralize(3, 0),
        neutralize(2, 1),
        merge,
    ]
}
