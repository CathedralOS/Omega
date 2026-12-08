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
