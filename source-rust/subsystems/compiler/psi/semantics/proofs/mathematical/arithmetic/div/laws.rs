use super::*;

mod bounds;
mod core_rem;
mod strict_mul;

#[allow(clippy::too_many_arguments)]
pub(in crate::arithmetic) fn emit_div_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    cmp: IntegerCompareOps,
    d: IntegerDivOps,
) -> Option<IntegerDivLaws> {
    let cr = core_rem::emit_core_rem_laws(arena, declarations, c, o, m, cmp, d)?;
    let bd = bounds::emit_bound_laws(arena, declarations, c, o, m, cmp, d, &cr)?;
    strict_mul::emit_strict_mul_laws(arena, declarations, c, o, m, cmp, d, &cr, &bd)
}
