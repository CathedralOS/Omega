/*
    Symbol assignment for call, transition and static-namespace targets.
    A call selects a source-visible declaration before the builtin roster, and
    compile-time machine and value arguments are stamped at their exact slots.
*/

mod calls;
mod static_namespaces;
mod transitions;

pub(crate) use calls::machine_entry_symbol;

pub(in crate::resolution::names) use calls::{
    SOURCE_CALL_KINDS, assign_call_machine_argument_symbols, assign_call_static_argument_symbol,
    assign_static_argument_symbol, assign_static_argument_symbols, resolve_call_target_symbol,
    resolve_free_call_target_symbol, resolve_free_machine_entry_state_symbol,
    resolve_static_machine_argument_symbol,
};
pub(in crate::resolution::names) use transitions::assign_transition_target_symbols;

pub(in crate::resolution::names) use static_namespaces::{
    normalize_expression_module_call, normalize_statement_module_call,
};

#[cfg(test)]
mod tests;
