//! Machine bodies, statements, expressions, transitions, dispatch, inline assembly, atomics, and reader rejections.

pub(in crate::read) mod assembly;
pub(in crate::read) mod atomics;
pub(in crate::read) mod dispatch;
#[path = "bodies/expressions/expressions.rs"]
pub(in crate::read) mod expressions;
#[path = "bodies/machine/machine.rs"]
pub(in crate::read) mod machine;
pub(in crate::read) mod rejections;
pub(in crate::read) mod statements;
pub(in crate::read) mod transitions;
