// Lower each legalized function against the validated target environment.
// Bind live incoming parameters at their ABI or hardware entry locations
// while constructing the function's virtual registers.

// Scope boundary: this module consumes legalized operations and their stored
// calling-convention plans; it does not recompute ABI layouts or allocate
// physical registers.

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
#[path = "selection/selection.rs"]
pub(crate) mod selection;

#[cfg(test)]
use legalized_operations::structural_inputs::structural_reference_input::reference_formation_geometry;
#[cfg(any(test, feature = "test-support"))]
#[cfg(feature = "test-support")]
pub use selection::ValidatedSelectedInstructions;
#[cfg(feature = "test-support")]
pub(crate) use selection::select_bound_instructions;
pub(crate) use selection::{SelectedInstructionError, select_bound_instructions_deferring};
