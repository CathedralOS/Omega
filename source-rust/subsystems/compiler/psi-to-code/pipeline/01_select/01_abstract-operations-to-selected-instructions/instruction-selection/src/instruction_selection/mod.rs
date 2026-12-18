// Entry point for the `instruction_selection` module: we pair target register
// constraints (`register_constraints`) with per-function lowering and validation
// (`selection`) to turn a `BoundExecutionPlan` into a `SelectedInstructionPlan`.
//
// `register_constraints` scans live incoming parameters and pins them to the
// fixed machine registers required by their calling convention or hardware
// entry. `selection` then lowers every legalized function against those
// constraints and validates the resulting selected instructions before handing
// them downstream to register allocation.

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
mod register_constraints;
#[path = "selection/selection.rs"]
mod selection;

#[cfg(test)]
use legalized_operations::structural_inputs::structural_reference_input::reference_formation_geometry;
#[cfg(any(test, feature = "test-support"))]
pub use selection::ValidatedSelectedInstructions;
pub(crate) use selection::{SelectedInstructionError, select_bound_instructions};
