//! Retain the accepted Build calls, their operands and the checked host receiver.

pub(crate) mod bindings;
#[cfg(feature = "legacy-typed-trees")]
pub(crate) mod companions;
pub(crate) mod receiver;
