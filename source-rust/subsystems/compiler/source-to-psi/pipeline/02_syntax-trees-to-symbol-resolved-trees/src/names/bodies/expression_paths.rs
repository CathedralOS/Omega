/*
    Symbol lookup for receiver paths, member accesses and call targets inside
    an expression table.

    There is no entry of its own; callers run these lookups in their own
    order. `expressions::references` uses all of them: `assign_call_symbol`
    resolves the receiver path with
    `resolve_expression_table_receiver_path_symbols`, writes the result onto
    the receiver with `stamp_receiver_path_symbols_in_table`, then selects the
    call target with `resolve_expression_table_call_target_symbol`;
    `assign_member_symbol` uses `resolve_expression_table_member_symbol`.
    `contracts` also calls `resolve_expression_table_call_target_symbol`.

    Children: `receivers` resolves receiver paths and members, `calls` selects
    a call target, `stamping` writes resolved symbols back into the table, and
    `projected_receivers` selects call targets for receivers reached through an
    index or a case payload (`needs_declared_projection` detects those).
    `scope` also reads `projected_receivers` directly.
*/

mod calls;
pub(in crate::resolution::names) mod projected_receivers;
mod receivers;
mod stamping;

pub(in crate::resolution::names) use calls::{
    resolve_callback_result_relation, resolve_expression_table_call_target_symbol,
};
pub(in crate::resolution::names) use projected_receivers::needs_declared_projection;
pub(in crate::resolution::names) use receivers::{
    assign_pattern_field_symbols, pattern_field_symbol, resolve_expression_table_member_symbol,
    resolve_expression_table_receiver_path_symbols, saved_payload_field_symbol,
};
pub(in crate::resolution::names) use stamping::stamp_receiver_path_symbols_in_table;
