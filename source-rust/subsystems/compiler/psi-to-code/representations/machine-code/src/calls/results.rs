// Emitted byte-interval record for storing a foreign call's scalar return value into its durable home.

use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForeignCallScalarResultRecord {
    pub home: UnitScalarHomeRecord,
    pub source: ValuePlacement,
    pub code_offset: usize, // Function-relative byte offset of the store/move into `home`.
    pub byte_count: usize,  // Byte length of that store/move sequence.
}
