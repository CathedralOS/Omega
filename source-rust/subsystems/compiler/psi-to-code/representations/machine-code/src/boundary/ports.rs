// Emitted byte-interval record for a privileged I/O port write effect.

use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortEffectRecord {
    pub psi_operation: OperationId,
    pub service: ServiceId,
    pub port: u16,
    pub value: u8,
    pub operation_ordinal: usize,
    pub code_offset: usize, // Byte offset of the port-write sequence within the emitted function body.
    pub byte_count: usize,  // Byte length of the port-write sequence starting at `code_offset`.
}
