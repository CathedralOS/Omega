/*
We construct and emit block-edge value transfers, structural-case branch targets,
descriptor copies, and scalar reference edge arguments for selected control-flow
edges.
*/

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
    pub wide_case_payload: bool,
    pub preparation: Vec<selected_instructions::SelectedInstruction>,
    pub cleanup: Vec<selected_instructions::SelectedInstruction>,
}

fn invalid(function: usize) -> SelectedInstructionError {
    SelectedInstructionError::FunctionProjectionMismatch { function }
}

fn instruction_count(function: &SelectedFunction) -> usize {
    function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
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
