/*
State-body statement lowering (`expressions::statement`): calls, transitions,
root bindings, inline assembly windows, and initializer types.
*/

pub(crate) mod statement;

#[cfg(test)]
mod initializer_type_tests;

#[cfg(test)]
mod scoped_field_tests;
