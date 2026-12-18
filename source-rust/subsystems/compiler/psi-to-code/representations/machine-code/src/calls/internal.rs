// Emitted internal Unit call records and their provenance sources.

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
    pub scalar_arguments: Vec<InternalUnitScalarCallArgumentRecord>,
    pub arguments: Vec<InternalUnitCallArgumentRecord>,
    pub claim_transfers: Vec<ClaimTransfer>,
    pub operation_ordinal: usize,
    pub code_offset: usize, // Function-relative byte offset of the emitted call sequence.
    pub byte_count: usize,  // Byte length of the emitted call sequence at `code_offset`.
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
