//! Statement, expression, call, and local-binding symbol assignment for bodies.

pub(crate) mod expression_paths;
#[path = "bodies/expressions/expressions.rs"]
pub(crate) mod expressions;
pub(crate) mod qualified_calls;
pub(crate) mod recursive_tail_calls;
pub(crate) mod repeated_locals;
#[path = "bodies/statements/statements.rs"]
pub(crate) mod statements;
