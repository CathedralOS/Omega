use super::*;

mod group_laws;
mod order_laws;

pub(super) fn emit_order_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
) -> Option<IntegerOrderLaws> {
    let g = group_laws::emit_group_laws(arena, declarations, c)?;
    order_laws::emit_order_core_laws(arena, declarations, c, g)
}
