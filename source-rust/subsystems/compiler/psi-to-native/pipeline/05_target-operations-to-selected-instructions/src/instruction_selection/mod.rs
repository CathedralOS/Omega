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
mod selection;
#[path = "selection/access_lifecycles/mod.rs"]
mod selection_access_lifecycles;
#[path = "selection/call_abi/mod.rs"]
mod selection_call_abi;
#[path = "selection/edge_transfers/mod.rs"]
mod selection_edge_transfers;
#[path = "selection/inputs/mod.rs"]
mod selection_inputs;
#[path = "selection/interrupts/mod.rs"]
mod selection_interrupts;
#[path = "selection/saturation.rs"]
mod selection_saturation;
#[path = "selection/scalar_graph/mod.rs"]
mod selection_scalar_graph;
#[path = "selection/shared_parameters.rs"]
mod selection_shared_parameters;
#[path = "selection/shift_count.rs"]
mod selection_shift_count;
#[path = "selection/structural/mod.rs"]
mod selection_structural;
#[path = "selection/views_and_bytes/mod.rs"]
mod selection_views_and_bytes;

#[cfg(test)]
use legalized_operations::structural_inputs::structural_reference_input::reference_formation_geometry;
#[cfg(any(test, feature = "test-support"))]
pub use selection::ValidatedSelectedInstructions;
pub(crate) use selection::{SelectedInstructionError, select_bound_instructions};
