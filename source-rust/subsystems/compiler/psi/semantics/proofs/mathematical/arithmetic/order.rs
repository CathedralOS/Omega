// Emits the zero-axiom additive group and total-order theory over `IntegerCore`.
//
// We split emission into two ordered stages: `group_laws` proves successor/predecessor
// cancellation, two-sided integer step induction (`int_step_ind`), and the additive
// abelian group identities, and `order_laws` consumes those handles to prove `int_le`
// and `int_lt` transitivity, substitution, monotonicity/antitonicity, binary numeral
// order steps, and the four-way divisor case split.

use super::*;

mod group_laws;
mod order_laws;

pub(super) fn emit_order_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
) -> Option<IntegerOrderLaws> {
    let group_laws = group_laws::emit_group_laws(arena, declarations, core)?;
    order_laws::emit_order_core_laws(arena, declarations, core, group_laws)
}
