// Witness-verified Euclidean division (`pos_div_rem`) and integer square root
// (`pos_isqrt_rem`) on `BinPos`.
//
// Computing division and isqrt directly by structural recursion on `BinPos` would
// require proving termination over binary bit-lengths. Instead, we define both
// operations through unary rollover counters on `Nat` (`nat_div.rs`, `nat_isqrt.rs`),
// establish `BinPos -> Int` arithmetic homomorphisms (`pos_homomorphisms.rs`), and
// lift the unary uniqueness theorems to pure binary hypotheses (`pos_div_sqrt.rs`).
//
// The payoff is at proof-check time: callers supply `(q, r)` or `(s, r)` witnesses
// and discharge `pos_div_rem_unique` / `pos_isqrt_rem_unique` using O(bits) binary
// `Refl` checks without ever reducing the unary counters.

use super::*;

mod nat_div;
mod nat_isqrt;
mod pos_div_sqrt;
mod pos_homomorphisms;

/// Proof of `int_succ (int_double x) = int_odd x`.
pub(super) fn succ_double(
    b: &Builder<'_>,
    c: IntegerCore,
    ba: IntegerBinaryAddLaws,
    x: TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let dx = b.app1(c.int_double, x);
    let ox = b.app1(c.int_odd, x);
    b.apps(
        b.c0(ba.int_succ_double),
        &[x, dx, ox, b.refl(i, dx), b.refl(i, ox)],
    )
}

/// Proof of `int_succ (int_odd x) = int_double (int_succ x)`.
pub(super) fn succ_odd(
    b: &Builder<'_>,
    c: IntegerCore,
    ba: IntegerBinaryAddLaws,
    x: TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let sx = b.app1(c.int_succ, x);
    let ox = b.app1(c.int_odd, x);
    let dsx = b.app1(c.int_double, sx);
    b.apps(
        b.c0(ba.int_succ_odd),
        &[x, sx, ox, dsx, b.refl(i, ox), b.refl(i, sx), b.refl(i, dsx)],
    )
}

/// Emit checked witness-verified Euclidean division (`pos_div_rem`) and integer square root
/// (`pos_isqrt_rem`) on `BinPos` with zero assumptions.
pub(in crate::arithmetic) fn emit_binary_div_sqrt_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    cmp: IntegerCompareOps,
    ba: IntegerBinaryAddLaws,
    ops: BinaryOps,
    arith: BinaryArithOps,
    bridge: BinaryIntBridge,
) -> Option<BinaryDivSqrtOps> {
    let nd = nat_div::emit_nat_div_ops(arena, declarations, c, o, m, cmp, ba, ops)?;
    let ni = nat_isqrt::emit_nat_isqrt_ops(arena, declarations, c, o, m, cmp, &nd)?;
    let ph = pos_homomorphisms::emit_pos_homomorphisms(
        arena,
        declarations,
        c,
        o,
        m,
        ba,
        ops,
        arith,
        bridge,
    )?;
    pos_div_sqrt::emit_pos_div_sqrt_ops(
        arena,
        declarations,
        c,
        o,
        ba,
        ops,
        arith,
        bridge,
        &nd,
        &ni,
        &ph,
    )
}
