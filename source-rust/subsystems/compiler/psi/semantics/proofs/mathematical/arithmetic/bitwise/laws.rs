// Orchestrates the four-stage emission of `IntegerBitwiseLaws` over `IntegerBitwiseOps`.
//
// The stages build strictly bottom-up:
//   1. `nat_bits.rs`: `nat_lsb`/`nat_half`/`nat_bit_cons` roundtrips and `nat_bit_op` fuel independence.
//   2. `comm_zero.rs`: commutativity, zero identities, and 1-bit `int_double`/`int_odd` step laws.
//   3. `order_pow2.rs`: non-negative `int_and`/`int_or` range bounds and `int_or_lt_pow2`.
//   4. `split_signed.rs`: `2^k` block-splitting and signed-left range bounds, assembling `IntegerBitwiseLaws`.

use super::*;

mod comm_zero;
mod nat_bits;
mod order_pow2;
mod split_signed;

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
    let op2 = order_pow2::emit_order_pow2_laws(arena, declarations, c, o, p, bw, &nb, &cz)?;
    split_signed::emit_split_signed_laws(arena, declarations, c, o, m, p, bw, ba, &nb, &cz, &op2)
}
