use super::*;
use crate::{InternalUnitCallArgumentRecord, InternalUnitScalarCallArgumentRecord};

pub fn unit_call_arguments(
    calls: &[InternalUnitCallRecord],
) -> impl Iterator<Item = &InternalUnitCallArgumentRecord> + '_ {
    calls.iter().flat_map(|call| &call.arguments)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InternalUnitCallRecord {
    pub source: InternalUnitCallSource,
    pub owner: CallSiteOwner,
    pub target: MachineId,
    pub result: Option<ScalarType>,
    pub semantic_result: Option<AbstractResult>,
    pub structural_result: Option<InternalStructuralCallResult>,
    pub scalar_arguments: Vec<InternalUnitScalarCallArgumentRecord>,
    pub arguments: Vec<InternalUnitCallArgumentRecord>,
    pub claim_transfers: Vec<ClaimTransfer>,
    pub operation_ordinal: usize,
    pub code_offset: usize,
    pub byte_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InternalStructuralCallResult {
    pub operation_result: terminal_psi::StructuralOperationResult,
    pub result_home: Option<InternalStructuralResultHomeRecord>,
    pub function_result: StructuralResultDeclaration,
    pub returned_claims: Vec<ClaimId>,
    pub caller_result_placement: ValuePlacement,
    pub callee_result_placement: ValuePlacement,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InternalStructuralResultHomeRecord {
    pub requirement: target_vocabulary::TargetStructuralHomeRequirement,
    pub home_byte_offset: u32,
    pub code_offset: usize,
    pub byte_count: usize,
    pub bytes: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InternalUnitCallSource {
    ProgramEntry {
        boundary: BoundaryMachineId,
        entry: MachineId,
        source_signature: [u8; 32],
        completion_claim_sources: Vec<target_vocabulary::CompletionClaimSource>,
        completion_receipts: Vec<CompletionReceipt>,
    },
    Authored,
    InstalledProvider {
        boundary: BoundaryMachineId,
        provider: Box<ProviderCandidateConformance>,
        completion_claim_sources: Vec<operation_evidence::completion_claims::CompletionClaimSource>,
        completion_receipts: Vec<CompletionReceipt>,
    },
}
