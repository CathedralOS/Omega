// Derives the IDT gate byte offset and fragmented field layout for an installed interrupt callback.

use super::{SelectedInstructionError, failure};
use calling_conventions::InterruptGateAddress;
use layout_plans::LayoutPlacementReport;

pub(crate) fn prepare(
    placements: &[LayoutPlacementReport],
    table_bytes: u32,
) -> Result<InterruptGateAddress, SelectedInstructionError> {
    calling_conventions::interrupt_gate_address(placements, table_bytes).map_err(failure)
}
