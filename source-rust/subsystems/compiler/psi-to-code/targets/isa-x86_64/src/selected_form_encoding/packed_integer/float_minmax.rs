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
        (F32x4, false) => xmm3!(Vminps, destination_reg, left_reg, right_reg),
        (F32x4, true) => xmm3!(Vmaxps, destination_reg, left_reg, right_reg),
        (F64x2, false) => xmm3!(Vminpd, destination_reg, left_reg, right_reg),
        (F64x2, true) => xmm3!(Vmaxpd, destination_reg, left_reg, right_reg),
        (F32x8, false) => ymm3!(VminpsYmm, destination_reg, left_reg, right_reg),
        (F32x8, true) => ymm3!(VmaxpsYmm, destination_reg, left_reg, right_reg),
    };
    const UNORD_Q: u8 = 3;
    let nan_mask = |value_reg| match lanes {
        F32x4 => xmm3!(Vcmpps, value_reg, value_reg, value_reg, predicate = UNORD_Q),
        F64x2 => xmm3!(Vcmppd, value_reg, value_reg, value_reg, predicate = UNORD_Q),
        F32x8 => ymm3!(
            VcmppsYmm,
            value_reg,
            value_reg,
            value_reg,
            predicate = UNORD_Q
        ),
    };
    let and_not = |destination_reg, left_reg, right_reg| match lanes {
        F32x8 => ymm3!(VpandnYmm, destination_reg, left_reg, right_reg),
        F32x4 | F64x2 => xmm3!(Vpandn, destination_reg, left_reg, right_reg),
    };
    let or = |destination_reg, left_reg, right_reg| match lanes {
        F32x8 => ymm3!(VporYmm, destination_reg, left_reg, right_reg),
        F32x4 | F64x2 => xmm3!(Vpor, destination_reg, left_reg, right_reg),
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
        (F32x8, true) => ymm3!(VpandYmm, destination, 2, 3),
        (_, true) => xmm3!(Vpand, destination, 2, 3),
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
