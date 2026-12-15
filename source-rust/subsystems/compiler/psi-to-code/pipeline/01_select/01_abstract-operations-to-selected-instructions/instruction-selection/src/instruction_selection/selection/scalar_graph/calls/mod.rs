//! Direct, unit, cleanup, and normalized foreign call lowering and argument staging.

pub(crate) mod call_arguments;
pub(crate) mod cleanup_call;
#[path = "normalized_foreign/normalized_foreign.rs"]
pub(crate) mod normalized_foreign;
pub(crate) mod scalar_call;
pub(crate) mod tail_call;
pub(crate) mod unit_call;
