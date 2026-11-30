use crate::{BoundaryMachineId, StructuralFieldId, StructuralTypeId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum StructuralPlaceKind {
    Parameter {
        position: u32,
    },
    BlockParameter {
        block: crate::BlockId,
        position: u32,
    },
    Result,
    OperationResult {
        producer: crate::OperationId,
        structural_type: StructuralTypeId,
    },
    ByteSequenceLiteral {
        declaration_ordinal: u32,
        structural_type: StructuralTypeId,
    },
    ProviderAttachment {
        attachment: StructuralTypeId,
        field: StructuralFieldId,
        boundary: BoundaryMachineId,
    },
    TrivialAffineLocal {
        declaration_ordinal: u32,
        structural_type: StructuralTypeId,
        construction: Option<AffineConstructionElement>,
    },
}

impl StructuralPlaceKind {
    pub fn produced_structural_type(&self) -> Option<StructuralTypeId> {
        match self {
            Self::OperationResult {
                structural_type, ..
            }
            | Self::ByteSequenceLiteral {
                structural_type, ..
            }
            | Self::TrivialAffineLocal {
                structural_type, ..
            } => Some(*structural_type),
            _ => None,
        }
    }

    pub fn as_operation_result(&self) -> Option<(crate::OperationId, StructuralTypeId)> {
        match self {
            Self::OperationResult {
                producer,
                structural_type,
            } => Some((*producer, *structural_type)),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct AffineConstructionElement {
    pub root_structural_type: StructuralTypeId,
    pub index: u64,
}
