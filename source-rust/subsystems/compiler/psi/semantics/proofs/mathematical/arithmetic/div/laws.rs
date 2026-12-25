// Orchestrates the three-stage emission of `IntegerDivLaws` over `IntegerDivOps`.
//
// The stages build bottom-up:
//   1. `core_rem.rs`: `nat_div_rem_spec`, `int_quot_rem_eq`, remainder signs, and dividend bounds.
//   2. `bounds.rs`: remainder `< |b|` bounds and non-strict quotient interval bounds.
//   3. `strict_mul.rs`: strict quotient interval bounds and `int_rem (k * b) b = 0`, assembling `IntegerDivLaws`.

use super::*;

mod bounds;
mod core_rem;
mod strict_mul;

pub(in crate::arithmetic) fn emit_div_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    div_ops: IntegerDivOps,
) -> Option<IntegerDivLaws> {
    let cr = core_rem::emit_core_rem_laws(
        arena,
        declarations,
        core,
        order_laws,
        mul_laws,
        cmp,
        div_ops,
    )?;
    let bd = bounds::emit_bound_laws(
        arena,
        declarations,
        core,
        order_laws,
        mul_laws,
        cmp,
        div_ops,
        &cr,
    )?;
    strict_mul::emit_strict_mul_laws(
        arena,
        declarations,
        core,
        order_laws,
        mul_laws,
        div_ops,
        &cr,
        &bd,
    )
}
