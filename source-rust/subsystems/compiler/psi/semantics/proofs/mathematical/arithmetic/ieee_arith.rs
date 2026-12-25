// Bit-exact IEEE-754 binary32/binary64 arithmetic operations, format conversions,
// and the widening-roundtrip theorem over `IeeeMeaning` (`BinInt`-backed) inside the
// mathematical kernel, with zero kernel assumptions.
//
// We split the emitted declarations into four staged bundles so callers only pull in
// the operations they need:
//   - `IeeeBasicOps` (`basic_ops.rs`): bit-list helpers, `negate`, `min`, `max`,
//     exact `f32 -> f64` widening, and nearest-even `f64 -> f32` narrowing.
//   - `IeeeNarrowWidenLaw` (`narrow_widen.rs`): `narrow_64_to_32 (widen_32_to_64 x) = x`.
//   - `IeeeArithOps` (`arith_ops.rs`): dyadic decode/round, `add`, `sub`, `mul`, `fma`,
//     and `from_bin_int` across all four IEEE-754 rounding directions (`RNE`, `RTZ`, `RTP`, `RTN`).
//   - `IeeeDivSqrtOps` (`div_sqrt_ops.rs`): `ieee_div`, `ieee_sqrt`, and their pure-binary
//     `Refl` witness-evaluation lemmas (`ieee_div_fin_eq`, `ieee_sqrt_fin_eq`).

// Helper functions in this anchor file (`count_lit`, `pos_lit`, `bi_lit`, `two_*`,
// `bind_pis`/`bind_lams`/`bind_lams_shifted`, `fold_arrows`) are shared across the
// four submodules to keep kernel term construction concise.

use super::*;

/// Checked basic IEEE-754 meaning operations (`negate`, `min`, `max`, exact widening
/// `f32 -> f64`, and nearest-even narrowing `f64 -> f32`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IeeeBasicOps {
    pub bit_list: u32, // `BitList := BNil | B0 BitList | B1 BitList` for mantissa bit slices.
    pub bit_nil: u32,
    pub bit_0: u32,
    pub bit_1: u32,
    pub bit_list_rec: u32,
    pub count: u32, // Unary counter inductive used for bounded bit-slice splits/padding.
    pub count_z: u32,
    pub count_s: u32,
    pub count_rec: u32,
    pub split_bits_ty: u32, // Result of splitting a `BinPos` at a fixed low-bit count.
    pub split_small: u32,
    pub split_full: u32,
    pub split_bits_rec: u32,
    pub split_bits: u32,
    pub prepend_bits: u32,
    pub prepend_zeros: u32,
    pub bitlist_all_zero: u32,
    pub ieee_negate: u32,
    pub ieee_min: u32,
    pub ieee_max: u32,
    pub ieee_widen_32_to_64: u32,
    pub ieee_narrow_64_to_32: u32,
    // Internal declarations shared with `IeeeNarrowWidenLaw`.
    pub(super) strip_ty: u32,
    pub(super) strip_mk: u32,
    pub(super) strip_rec: u32,
    pub(super) sl_ty: u32,
    pub(super) sl_mk: u32,
    pub(super) sl_rec: u32,
    pub(super) narrow_ty: u32,
    pub(super) narrow_zero: u32,
    pub(super) narrow_inf: u32,
    pub(super) narrow_fin: u32,
    pub(super) narrow_rec: u32,
    pub(super) rem_info_ty: u32,
    pub(super) ri_mk: u32,
    pub(super) ri_rec: u32,
    pub(super) strip_msb: u32,
    pub(super) split_bitlist: u32,
    pub(super) bitlist_all_one: u32,
    pub(super) bitlist_to_bin: u32,
    pub(super) pad_to_bits: u32,
    pub(super) bitlist_rem_info: u32,
    pub(super) round_up_pos: u32,
    pub(super) widen_sub_dispatch: u32,
    pub(super) widen_mag: u32,
    pub(super) narrow_sub: u32,
    pub(super) narrow_norm: u32,
    pub(super) narrow_after_7: u32,
    pub(super) narrow_after_52: u32,
    pub(super) narrow_mag: u32,
    pub(super) wrap_narrow_res: u32,
}

/// Checked zero-axiom widening roundtrip theorem
/// `∀ x : IeeeMeaning. ieee_narrow_64_to_32 (ieee_widen_32_to_64 x) = x`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IeeeNarrowWidenLaw {
    pub ieee_narrow_widen_32: u32,
}

/// Checked IEEE-754 binary32/binary64 arithmetic operations across all four IEEE-754
/// rounding directions (`RNE`, `RTZ`, `RTP`, `RTN`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IeeeArithOps {
    pub fmt_ty: u32, // `IeeeFmt := Fmt32 | Fmt64`.
    pub fmt_32: u32,
    pub fmt_64: u32,
    pub fmt_rec: u32,
    pub dir_ty: u32, // `RoundDir := RNE | RTZ | RTP | RTN`.
    pub dir_rne: u32,
    pub dir_rtz: u32,
    pub dir_rtp: u32,
    pub dir_rtn: u32,
    pub dir_rec: u32,
    pub dec_ty: u32, // Decoded finite dyadic `(sign, mantissa, exponent)`.
    pub dec_mk: u32,
    pub dec_rec: u32,
    pub ieee_decode: u32,
    pub ieee_round_dyadic: u32,
    pub ieee_add: u32,
    pub ieee_sub: u32,
    pub ieee_mul: u32,
    pub ieee_fma: u32,
    pub ieee_from_bin_int: u32,
    pub pos_bit_len: u32,
    pub pos_to_count: u32,
}

/// Checked bit-exact IEEE-754 binary32/binary64 division (`ieee_div`) and square root
/// (`ieee_sqrt`) across all four rounding directions, with witness-verified evaluation
/// lemmas (`ieee_div_fin_eq`, `ieee_sqrt_fin_eq`) that check in pure binary `Refl`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IeeeDivSqrtOps {
    pub div_num: u32, // Scaled positive dividend numerator for binary32/binary64 division.
    pub div_den: u32, // Scaled positive divisor denominator.
    pub div_exp: u32, // Target dyadic exponent of the rounded quotient.
    pub sqrt_rad: u32, // Scaled positive radicand for `ieee_sqrt`.
    pub sqrt_exp: u32, // Target dyadic exponent of the rounded square root.
    pub ieee_div_from_qr: u32, // Rounds an already-computed `(q, r)` witness into `IeeeMeaning`.
    pub ieee_div: u32,
    pub ieee_div_fin_eq: u32, // Pure-binary `Refl` witness-verification lemma for finite `ieee_div`.
    pub ieee_sqrt: u32,
    pub ieee_sqrt_fin_eq: u32, // Pure-binary `Refl` witness-verification lemma for finite `ieee_sqrt`.
}

fn count_lit(builder: &Builder<'_>, cz: u32, cs: u32, count: u32) -> TermHandle {
    let mut term = builder.c0(cz);
    for _ in 0..count {
        term = builder.app1(cs, term);
    }
    term
}

fn pos_lit(builder: &Builder<'_>, bin: BinaryOps, value: u128) -> TermHandle {
    let mut arena = builder.arena.borrow_mut();
    bin_pos_literal(&mut arena, bin, value)
}

fn bi_lit(builder: &Builder<'_>, bin: BinaryOps, neg: bool, mag: u128) -> TermHandle {
    let mut arena = builder.arena.borrow_mut();
    bin_int_literal(&mut arena, bin, neg, mag)
}

fn two_not(builder: &Builder<'_>, bit: TermHandle) -> TermHandle {
    let motive = builder.lam("_", builder.two(), |builder| builder.two());
    builder.case_two(motive, builder.two_one(), builder.two_zero(), bit)
}

fn two_and(builder: &Builder<'_>, left_bit: TermHandle, right_bit: TermHandle) -> TermHandle {
    let motive = builder.lam("_", builder.two(), |builder| builder.two());
    builder.case_two(motive, builder.two_zero(), right_bit, left_bit)
}

fn two_or(builder: &Builder<'_>, left_bit: TermHandle, right_bit: TermHandle) -> TermHandle {
    let motive = builder.lam("_", builder.two(), |builder| builder.two());
    builder.case_two(motive, right_bit, builder.two_one(), left_bit)
}

fn two_xor(builder: &Builder<'_>, left_bit: TermHandle, right_bit: TermHandle) -> TermHandle {
    let motive = builder.lam("_", builder.two(), |builder| builder.two());
    builder.case_two(motive, right_bit, two_not(builder, right_bit), left_bit)
}

fn bind_pis(
    builder: &Builder<'_>,
    binders: &[(&'static str, TermHandle)],
    body: impl FnOnce(&Builder<'_>) -> TermHandle,
) -> TermHandle {
    match binders {
        [] => body(builder),
        [(name, ty), rest @ ..] => builder.pi(name, *ty, |builder| bind_pis(builder, rest, body)),
    }
}

fn bind_lams(
    builder: &Builder<'_>,
    binders: &[(&'static str, TermHandle)],
    body: impl FnOnce(&Builder<'_>) -> TermHandle,
) -> TermHandle {
    match binders {
        [] => body(builder),
        [(name, ty), rest @ ..] => builder.lam(name, *ty, |builder| bind_lams(builder, rest, body)),
    }
}

fn bind_lams_shifted(
    builder: &Builder<'_>,
    binders: &[(&'static str, TermHandle)],
    depth: u32,
    body: impl FnOnce(&Builder<'_>) -> TermHandle,
) -> TermHandle {
    match binders {
        [] => body(builder),
        [(name, ty), rest @ ..] => {
            let shifted = if depth == 0 {
                *ty
            } else {
                builder.shift(*ty, 0, depth)
            };
            builder.lam(name, shifted, |builder| {
                bind_lams_shifted(builder, rest, depth + 1, body)
            })
        }
    }
}

fn fold_arrows(builder: &Builder<'_>, hyps: &[TermHandle], goal: TermHandle) -> TermHandle {
    hyps.iter().rev().fold(goal, |accumulator, &hypothesis| {
        builder.arrow(hypothesis, accumulator)
    })
}

mod arith_ops;
mod basic_ops;
mod div_sqrt_ops;
mod narrow_widen;

pub(super) use arith_ops::emit_ieee_arith_ops;
pub(super) use basic_ops::emit_ieee_basic_ops;
pub(super) use div_sqrt_ops::emit_ieee_div_sqrt_ops;
pub(super) use narrow_widen::emit_ieee_narrow_widen_law;
