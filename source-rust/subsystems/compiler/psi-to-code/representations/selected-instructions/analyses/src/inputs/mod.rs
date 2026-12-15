//! Selected-program views, optimization inputs, stage handoff, and work accounting.

pub(crate) mod handoff;
pub(crate) mod optimization_input;
#[path = "selected_input/selected_input.rs"]
pub(crate) mod selected_input;
pub mod work_accounting;
