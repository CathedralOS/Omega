// Validates the active `(machine, block, next_operation)` cursor against the resolved block's operation count before metering or dispatch.

// The terminator occupies exactly one position after the last operation.
// A stale position must fail before metering or dispatch.
pub(super) enum Position {
    Operation(usize),
    Terminator,
    Invalid,
}

#[inline]
pub(super) fn position(
    active_machine: u64,
    active_block: u64,
    next_operation: usize,
    machine: u64,
    block: u64,
    operation_count: usize,
) -> Position {
    if active_machine != machine || active_block != block || next_operation > operation_count {
        Position::Invalid
    } else if next_operation == operation_count {
        Position::Terminator
    } else {
        Position::Operation(next_operation)
    }
}
