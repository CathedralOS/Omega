use super::*;

mod comm_zero;
mod nat_bits;
mod order_pow2;
mod split_signed;

#[allow(clippy::too_many_arguments)]
pub(in crate::arithmetic) fn emit_bitwise_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    p: IntegerPow2Laws,
    bw: IntegerBitwiseOps,
    ba: IntegerBinaryAddLaws,
) -> Option<IntegerBitwiseLaws> {
    let nb = nat_bits::emit_nat_bit_lemmas(arena, declarations, c, o, bw)?;
    let cz = comm_zero::emit_comm_zero_laws(arena, declarations, c, o, m, p, bw, &nb)?;
    let op2 = order_pow2::emit_order_pow2_laws(arena, declarations, c, o, m, p, bw, &nb, &cz)?;
    split_signed::emit_split_signed_laws(arena, declarations, c, o, m, p, bw, ba, &nb, &cz, &op2)
}
