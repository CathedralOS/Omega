// Anchor for control-flow edge transfers in instruction selection. When a
// selected edge carries preparation work, cleanup actions, parallel scalar
// block-parameter copies, structural-case payload loads, whole-value
// descriptor copies, scalar-reference copies, or address stores, we materialize
// an `EdgeTransfer` bridge block so those parallel transfers execute in a
// well-defined order before jumping to the target block.
//
// `construction` drives bridge-block creation and fallthrough branch inversion;
// `descriptors`, `scalar_references`, `addresses`, and `construction::structural_case`
// emit the individual transfer families through the shared `emission::Emission`
// builder.

use crate::instruction_selection::selection::model::SelectedInstructionError;
use selected_instructions::{SelectedBlockOrigin, SelectedSuccessorRole, SelectedValueTransport};
use selected_instructions::{SelectedFunction, VirtualRegisterId};
pub(crate) mod addresses;
#[path = "construction/construction.rs"]
pub(crate) mod construction;
pub(crate) mod descriptors;
pub(crate) mod emission;
pub(crate) mod scalar_references;
pub(crate) use construction::prepare;

pub(crate) struct EdgeWork {
    pub edge: semantic_vocabulary::EdgeId,
    pub wide_case_payload: bool, // Forces bridge creation even when scalar case payloads are unused (128-bit slots).
    pub preparation: Vec<selected_instructions::SelectedInstruction>, // Runs before snapshotting edge inputs.
    pub cleanup: Vec<selected_instructions::SelectedInstruction>, // Runs after snapshotting inputs and before storing destinations.
}

fn invalid(function: usize) -> SelectedInstructionError {
    SelectedInstructionError::FunctionProjectionMismatch { function }
}

// Pending instructions already have IDs even before their bridge blocks exist.
pub(crate) fn instruction_count(function: &SelectedFunction, edge_work: &[EdgeWork]) -> usize {
    function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .chain(
            edge_work
                .iter()
                .map(|work| work.preparation.len() + work.cleanup.len()),
        )
        .sum()
}

fn stored_transport(
    transport: selected_instructions::SelectedStructuralTransport,
) -> Option<(
    VirtualRegisterId,
    u32,
    selected_instructions::LocalStorageSlotId,
    u32,
    u16,
)> {
    match transport {
        selected_instructions::SelectedStructuralTransport::Unused
        | selected_instructions::SelectedStructuralTransport::Address { .. }
        | selected_instructions::SelectedStructuralTransport::ScalarReference { .. } => None,
        selected_instructions::SelectedStructuralTransport::WholeValue {
            argument,
            source_byte_offset,
            destination,
            byte_size,
            alignment,
        } => Some((
            argument,
            source_byte_offset,
            destination,
            byte_size,
            alignment,
        )),
    }
}
