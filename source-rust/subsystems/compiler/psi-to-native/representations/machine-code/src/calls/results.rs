use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForeignCallScalarResultRecord {
    pub home: UnitScalarHomeRecord,
    pub source: ValuePlacement,
    pub code_offset: usize,
    pub byte_count: usize,
}
