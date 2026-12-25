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
    builder: &Builder<'_>,
    core: IntegerCore,
    binary_add_laws: IntegerBinaryAddLaws,
    value_term: TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let dx = builder.app1(core.int_double, value_term);
    let ox = builder.app1(core.int_odd, value_term);
    builder.apps(
        builder.c0(binary_add_laws.int_succ_double),
        &[
            value_term,
            dx,
            ox,
            builder.refl(int_type, dx),
            builder.refl(int_type, ox),
        ],
    )
}

/// Proof of `int_succ (int_odd x) = int_double (int_succ x)`.
pub(super) fn succ_odd(
    builder: &Builder<'_>,
    core: IntegerCore,
    binary_add_laws: IntegerBinaryAddLaws,
    value_term: TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let sx = builder.app1(core.int_succ, value_term);
    let ox = builder.app1(core.int_odd, value_term);
    let dsx = builder.app1(core.int_double, sx);
    builder.apps(
        builder.c0(binary_add_laws.int_succ_odd),
        &[
            value_term,
            sx,
            ox,
            dsx,
            builder.refl(int_type, ox),
            builder.refl(int_type, sx),
            builder.refl(int_type, dsx),
        ],
    )
}

/// Emit checked witness-verified Euclidean division (`pos_div_rem`) and integer square root
/// (`pos_isqrt_rem`) on `BinPos` with zero assumptions.
pub(in crate::arithmetic) fn emit_binary_div_sqrt_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    binary_add_laws: IntegerBinaryAddLaws,
    ops: BinaryOps,
    arith: BinaryArithOps,
    bridge: BinaryIntBridge,
) -> Option<BinaryDivSqrtOps> {
    let nd = nat_div::emit_nat_div_ops(
        arena,
        declarations,
        core,
        order_laws,
        mul_laws,
        cmp,
        binary_add_laws,
        ops,
    )?;
    let ni =
        nat_isqrt::emit_nat_isqrt_ops(arena, declarations, core, order_laws, mul_laws, cmp, &nd)?;
    let ph = pos_homomorphisms::emit_pos_homomorphisms(
        arena,
        declarations,
        core,
        order_laws,
        mul_laws,
        binary_add_laws,
        ops,
        arith,
        bridge,
    )?;
    pos_div_sqrt::emit_pos_div_sqrt_ops(
        arena,
        declarations,
        core,
        order_laws,
        binary_add_laws,
        ops,
        arith,
        bridge,
        &nd,
        &ni,
        &ph,
    )
}
