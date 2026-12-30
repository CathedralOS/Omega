// Scalar and structural call-argument source descriptors and emitted transfer byte intervals.

use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForeignCallScalarArgumentRecord {
    pub parameter_index: u32,
    pub source: InternalUnitScalarArgumentSourceRecord,
    pub placement: ValuePlacement,
    pub code_offset: usize, // Byte offset of the argument-setup instructions within the function body.
    pub byte_count: usize,  // Byte length of the argument-setup interval starting at `code_offset`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InternalUnitCallArgumentRecord {
    pub place: PlaceId,
    pub access: terminal_psi::StructuralAccess,
    pub path: Vec<StructuralPathSegment>,
    pub root_structural_type: StructuralTypeId,
    pub structural_type: StructuralTypeId,
    pub shape: ValueShape,
    pub source_byte_offset: u32,
    pub source_location: crate::StructuralSourceLocation,
    pub call_stack_bytes: u32,
    pub fixed_array_length: Option<u64>,
    pub element_stride: Option<u32>,
    pub source: InternalUnitStructuralArgumentSourceRecord,
    pub destination: ValuePlacement,
    pub code_offset: usize, // Byte offset of the structural copy/setup sequence within the function body.
    pub byte_count: usize,  // Byte length of the transfer sequence at `code_offset`.
    pub bytes: Vec<u8>,     // Exact emitted transfer bytes captured for replay verification.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InternalUnitStructuralArgumentSourceRecord {
    Placement(ValuePlacement),
    EstablishedPrimitiveLocal { psi_operation: OperationId },
    EstablishedByteView { psi_operation: OperationId },
    EstablishedElementView { psi_operation: OperationId },
    BlockParameter { block: BlockId, place: PlaceId },
}

impl InternalUnitStructuralArgumentSourceRecord {
    pub fn placement(&self) -> Option<&ValuePlacement> {
        match self {
            Self::Placement(placement) => Some(placement),
            Self::EstablishedPrimitiveLocal { .. }
            | Self::EstablishedByteView { .. }
            | Self::EstablishedElementView { .. }
            | Self::BlockParameter { .. } => None,
        }
    }
}

impl From<ValuePlacement> for InternalUnitStructuralArgumentSourceRecord {
    fn from(placement: ValuePlacement) -> Self {
        Self::Placement(placement)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InternalUnitScalarArgumentSourceRecord {
    SelectedProcessExit {
        source_value: ValueId,
        scalar_type: ScalarType,
        instruction: selected_instructions::SelectedInstructionId,
    },
    SelectedCall {
        source_value: ValueId,
        scalar_type: ScalarType,
        instruction: selected_instructions::SelectedInstructionId,
    },
    SelectedBoundary {
        source_value: ValueId,
        scalar_type: ScalarType,
        instruction: selected_instructions::SelectedInstructionId,
        scratch_byte_offset: u64,
    },
    Parameter {
        parameter_index: u32,
        source_value: ValueId,
        scalar_type: ScalarType,
        location: UnitScalarParameterLocationRecord,
    },
    IntegerImmediate {
        defining_operation: OperationId,
        source_value: ValueId,
        scalar_type: IntegerType,
        value: IntegerValue,
    },
    BooleanImmediate {
        defining_operation: OperationId,
        source_value: ValueId,
        value: bool,
        definition_ordinal: usize,
    },
    Home(UnitScalarHomeRecord),
}

impl InternalUnitScalarArgumentSourceRecord {
    pub const fn source_value(self) -> ValueId {
        match self {
            Self::SelectedProcessExit { source_value, .. }
            | Self::SelectedBoundary { source_value, .. }
            | Self::SelectedCall { source_value, .. } => source_value,
            Self::Parameter { source_value, .. } => source_value,
            Self::IntegerImmediate { source_value, .. } => source_value,
            Self::BooleanImmediate { source_value, .. } => source_value,
            Self::Home(home) => home.source_value,
        }
    }

    pub const fn scalar_type(self) -> ScalarType {
        match self {
            Self::SelectedProcessExit { scalar_type, .. }
            | Self::SelectedBoundary { scalar_type, .. }
            | Self::SelectedCall { scalar_type, .. } => scalar_type,
            Self::Parameter { scalar_type, .. } => scalar_type,
            Self::IntegerImmediate { scalar_type, .. } => ScalarType::Integer(scalar_type),
            Self::BooleanImmediate { .. } => {
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
            }
            Self::Home(home) => home.scalar_type,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InternalUnitScalarCallArgumentRecord {
    pub parameter_index: u32,
    pub source: InternalUnitScalarArgumentSourceRecord,
    pub destination: ValuePlacement,
    pub code_offset: usize,
    pub byte_count: usize,
}
