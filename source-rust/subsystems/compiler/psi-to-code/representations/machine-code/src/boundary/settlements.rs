// Physical settlement, result, and byte-sequence argument records for emitted boundary calls.

use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryScalarResultRecord {
    pub value: ValueId,
    pub scalar_type: ScalarType,
    pub placement: ValuePlacement,
    pub return_edge: EdgeId, // Exact terminal edge that returns this boundary-produced value.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryStructuralResultRecord {
    pub defining_operation: OperationId,
    pub result: StructuralOperationResult,
    pub declaration: StructuralTypeDeclaration, // Retained for independent realization replay.
    pub layout: ConventionalSumLayout,
    pub home_byte_offset: u32, // Offset within the complete allocated Unit frame.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryResultRecord {
    Unit,
    Scalar(BoundaryScalarResultRecord),
    Structural(BoundaryStructuralResultRecord),
}

impl BoundaryResultRecord {
    pub const fn is_unit(&self) -> bool {
        matches!(self, Self::Unit)
    }

    pub const fn scalar(&self) -> Option<&BoundaryScalarResultRecord> {
        match self {
            Self::Scalar(result) => Some(result),
            Self::Unit | Self::Structural(_) => None,
        }
    }

    record_storage::enum_variant_accessor!(structural, Structural; BoundaryStructuralResultRecord; Self::Unit | Self::Scalar(_));
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundarySettlementRecord {
    pub invocation_site: semantic_vocabulary::InvocationSite,
    pub boundary: BoundaryMachineId,
    pub execution: BoundaryExecutionRecord,
    pub realization: BoundaryRealization,
    pub scalar_arguments: std::sync::Arc<[BoundaryScalarArgument]>,
    pub runtime_scalar_arguments: std::sync::Arc<[ForeignCallScalarArgumentRecord]>,
    pub arguments: std::sync::Arc<[StructuralArgument]>,
    pub byte_sequence_arguments: std::sync::Arc<[BoundaryByteSequenceArgumentRecord]>,
    pub completion_claim_sources: std::sync::Arc<[CompletionClaimSource]>,
    pub completion_receipts: std::sync::Arc<[CompletionReceipt]>,
    pub completion_provider_custody: std::sync::Arc<[CompletionProviderCustodyBinding]>, // Non-authoritative cache; verifiers rederive via `derive_completion_provider_custody`.
    pub native_result: BoundaryResultRecord,
    pub operation_ordinal: usize,
    pub code_offset: usize, // Byte offset of this settlement's emitted sequence within the function body.
    pub byte_count: usize,  // Byte length of this settlement's emitted sequence.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryByteSequenceArgumentRecord {
    pub argument: StructuralArgument,
    pub literal_operation: OperationId,
    pub structural_type: StructuralTypeDeclaration,
    pub bytes: std::sync::Arc<[u8]>,
    pub code_offset: usize, // Byte offset in the function body where the argument address/length is materialized.
    pub code_byte_count: usize, // Byte length of the materialization code at `code_offset`.
    pub data_offset: usize, // Byte offset of `bytes` in the companion read-only data section.
    pub data_byte_count: usize, // Byte length of the stored slice in the data section.
}
