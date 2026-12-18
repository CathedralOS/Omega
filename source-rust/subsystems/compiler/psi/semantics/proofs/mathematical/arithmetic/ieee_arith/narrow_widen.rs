// Proves the zero-axiom IEEE-754 roundtrip law `ieee_narrow_64_to_32 (ieee_widen_32_to_64 x) = x`.
//
// We split the proof into two declaration stages over `IeeeBasicOps`:
// `bitlist_lemmas` proves generic length, append, zero-padding, and `split_bits`
// invertibility lemmas for `BitList` and `Count`, and `narrow_roundtrip` applies
// those lemmas across subnormal (`lm1` in `0..=22`), normal (`exp32` in `1..=254`),
// and out-of-range magnitudes to discharge `narrow_mag (widen_mag mag) = NFin mag`
// before lifting the equality to all `IeeeMeaning` values.
//
// The proof relies on `widen_mag` and `narrow_mag` in `basic_ops` using the same
// carry-free `split_bits 7` + `split_bits 4` exponent decomposition and on
// `narrow_norm` checking overflow only on the round-up branch, so zero-padded
// widened fractions reduce directly to `NFin` without inequality proofs.

use super::*;

mod bitlist_lemmas;
mod narrow_roundtrip;

/// Emit the zero-axiom proof of `ieee_narrow_widen_32` over [`IeeeBasicOps`].
pub(in crate::arithmetic) fn emit_ieee_narrow_widen_law(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    bin: BinaryOps,
    arith: BinaryArithOps,
    ieee: IeeeOps,
    basic: IeeeBasicOps,
) -> Option<IeeeNarrowWidenLaw> {
    let bl = bitlist_lemmas::emit_bitlist_lemmas(arena, declarations, bin, arith, basic)?;
    narrow_roundtrip::emit_narrow_roundtrip(arena, declarations, bin, arith, ieee, basic, &bl)
}
