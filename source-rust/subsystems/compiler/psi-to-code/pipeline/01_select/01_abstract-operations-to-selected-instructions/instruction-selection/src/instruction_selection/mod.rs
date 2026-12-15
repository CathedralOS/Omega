//! Select each function against the bound plan and target register constraints.

macro_rules! failed_display {
    ($type:ty, $message:literal) => {
        impl std::fmt::Display for $type {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, concat!($message, ": {:?}"), self)
            }
        }
    };
}

pub(crate) use legalized_operations::{native_geometry, structural_inputs};
mod register_constraints;
#[path = "selection/selection.rs"]
mod selection;

#[cfg(test)]
use legalized_operations::structural_inputs::structural_reference_input::reference_formation_geometry;
#[cfg(any(test, feature = "test-support"))]
pub use selection::ValidatedSelectedInstructions;
pub(crate) use selection::{SelectedInstructionError, select_bound_instructions};
