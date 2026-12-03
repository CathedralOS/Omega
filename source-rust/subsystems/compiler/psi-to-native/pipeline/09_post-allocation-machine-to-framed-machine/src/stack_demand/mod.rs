//! Select physical stack extents and call edges from current instructions.

mod physical;
pub use physical::{plan_physical_stack_program, plan_physical_stack_program_for_entry};
