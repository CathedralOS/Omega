//! Statement, expression, and operand-owner lowering for machine bodies.

pub(crate) mod expression;
pub(crate) mod operand_owners;
#[path = "bodies/statement/statement.rs"]
pub(crate) mod statement;
