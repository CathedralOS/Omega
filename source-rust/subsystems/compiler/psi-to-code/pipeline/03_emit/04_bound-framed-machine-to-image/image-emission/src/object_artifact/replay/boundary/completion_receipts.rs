// Support module for `replay::boundary`: checks completion-receipt and
// completion-provider custody invariants on a `BoundarySettlementRecord`,
// enforcing deterministic error precedence (`ArgumentPath` ->
// `ReceiptArgumentIndex` -> `ReceiptCustody` -> `ProviderCustody`).

#![deny(clippy::wildcard_enum_match_arm)]

use machine_code::{BoundarySettlementRecord, derive_completion_provider_custody};
use semantic_vocabulary::{ClaimId, ContentPlaceSegment, ContentPlaceVersion};
use target_vocabulary::CompletionClaimSource;
use terminal_psi::{CompletionReceipt, StructuralArgument, StructuralPathSegment};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CompletionCustodyError {
    ArgumentPath,
    ReceiptArgumentIndex,
    ReceiptCustody,
    ProviderCustody,
}

pub(crate) fn validate_completion_custody(
    settlement: &BoundarySettlementRecord,
    identities: &terminal_psi::TerminalIdentityTable,
) -> Result<(), CompletionCustodyError> {
    if settlement.arguments.iter().any(|argument| {
        argument.path.iter().any(
            |segment| matches!(segment, StructuralPathSegment::Field(identity) if *identity == terminal_psi::TerminalIdentityIndex::ABSENT),
        )
    }) {
        return Err(CompletionCustodyError::ArgumentPath);
    }
    if settlement.completion_receipts.iter().any(|receipt| {
        usize::try_from(receipt.argument_index)
            .map_or(true, |index| index >= settlement.arguments.len())
    }) {
        return Err(CompletionCustodyError::ReceiptArgumentIndex);
    }
    if !completion_receipts_have_exact_custody(
        identities,
        &settlement.arguments,
        &settlement.completion_claim_sources,
        &settlement.completion_receipts,
    ) {
        return Err(CompletionCustodyError::ReceiptCustody);
    }
    let execution_realization_pair_is_exact = match settlement.execution {
        machine_code::BoundaryExecutionRecord::AdmittedProvider(_) => {
            match settlement.realization {
                target_vocabulary::BoundaryRealization::HostedExitProcessI32(_) => false,
                target_vocabulary::BoundaryRealization::EmptyRunRelease
                | target_vocabulary::BoundaryRealization::RunPartition(_)
                | target_vocabulary::BoundaryRealization::RunSlice(_)
                | target_vocabulary::BoundaryRealization::ByteRun(_)
                | target_vocabulary::BoundaryRealization::ZeroedRun { .. }
                | target_vocabulary::BoundaryRealization::CoreResident(_)
                | target_vocabulary::BoundaryRealization::CoreResidentPinnedFieldMut { .. }
                | target_vocabulary::BoundaryRealization::CoreEach(_)
                | target_vocabulary::BoundaryRealization::StaticInterrupt { .. }
                | target_vocabulary::BoundaryRealization::AccessLifecycle { .. }
                | target_vocabulary::BoundaryRealization::ProgramImageRetainedSuffixStart
                | target_vocabulary::BoundaryRealization::WasmIntrinsic
                | target_vocabulary::BoundaryRealization::AlphaConsoleReadByte
                | target_vocabulary::BoundaryRealization::AlphaConsoleWriteByte
                | target_vocabulary::BoundaryRealization::AccessorScalarAccess(_)
                | target_vocabulary::BoundaryRealization::MetadataOnlyPort(_)
                | target_vocabulary::BoundaryRealization::DirectPortReadU8(_)
                | target_vocabulary::BoundaryRealization::LinuxWriteLine(_)
                | target_vocabulary::BoundaryRealization::HostedWriteByteI32(_)
                | target_vocabulary::BoundaryRealization::ClaimCompletionOnly(_)
                | target_vocabulary::BoundaryRealization::NearestIeeeFloatArithmetic(_) => true,
            }
        }
        machine_code::BoundaryExecutionRecord::CompilerBuiltin(builtin) => match builtin {
            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32 => matches!(
                settlement.realization,
                target_vocabulary::BoundaryRealization::HostedExitProcessI32(_)
            ),
            target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32 => matches!(
                settlement.realization,
                target_vocabulary::BoundaryRealization::HostedWriteByteI32(_)
            ),
            target_vocabulary::CompilerBuiltinExecution::FixedActivation(_)
            | target_vocabulary::CompilerBuiltinExecution::EmptyRunRelease
            | target_vocabulary::CompilerBuiltinExecution::RunPartition(_)
            | target_vocabulary::CompilerBuiltinExecution::RunSlice(_)
            | target_vocabulary::CompilerBuiltinExecution::ByteRun(_)
            | target_vocabulary::CompilerBuiltinExecution::ZeroedRun
            | target_vocabulary::CompilerBuiltinExecution::CoreResident(_)
            | target_vocabulary::CompilerBuiltinExecution::CoreResidentPinnedFieldMut
            | target_vocabulary::CompilerBuiltinExecution::CoreEach(_)
            | target_vocabulary::CompilerBuiltinExecution::StaticInterrupt { .. }
            | target_vocabulary::CompilerBuiltinExecution::AccessLifecycle { .. }
            | target_vocabulary::CompilerBuiltinExecution::AccessorScalarAccess { .. }
            | target_vocabulary::CompilerBuiltinExecution::ProgramImageRetainedSuffixStart
            | target_vocabulary::CompilerBuiltinExecution::ProgramStorageEntry
            | target_vocabulary::CompilerBuiltinExecution::WasmMemoryGrow
            | target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait32
            | target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait64
            | target_vocabulary::CompilerBuiltinExecution::WasmAtomicNotify
            | target_vocabulary::CompilerBuiltinExecution::AlphaConsoleReadByte
            | target_vocabulary::CompilerBuiltinExecution::AlphaConsoleWriteByte
            | target_vocabulary::CompilerBuiltinExecution::NearestIeeeFloatArithmetic { .. } => {
                false
            }
        },
        machine_code::BoundaryExecutionRecord::NativeBinding(_) => false,
    };
    if !execution_realization_pair_is_exact {
        return Err(CompletionCustodyError::ProviderCustody);
    }
    if derive_completion_provider_custody(
        settlement.execution,
        &settlement.completion_claim_sources,
        &settlement.completion_receipts,
    )
    .is_none_or(|expected| expected != settlement.completion_provider_custody)
    {
        return Err(CompletionCustodyError::ProviderCustody);
    }
    Ok(())
}

// Small-slice cutoff below which linear scan beats sorting/binary search and
// avoids heap allocation in claim uniqueness and receipt lookups.
const LINEAR_CLAIM_THRESHOLD: usize = 8;

fn source_claims_are_unique(sources: &[CompletionClaimSource]) -> bool {
    if sources.len() <= 1 {
        return true;
    }
    if sources.len() <= LINEAR_CLAIM_THRESHOLD {
        for index in 1..sources.len() {
            let claim = sources[index].claim();
            if sources[..index].iter().any(|prev| prev.claim() == claim) {
                return false;
            }
        }
        return true;
    }
    if sources
        .windows(2)
        .all(|pair| pair[0].claim() < pair[1].claim())
    {
        return true;
    }
    let mut claims: Vec<ClaimId> = sources.iter().map(CompletionClaimSource::claim).collect();
    claims.sort_unstable();
    claims.windows(2).all(|pair| pair[0] != pair[1])
}

// Three-tier lookup over unique `CompletionReceipt` rows: linear scan for
// <= 8 receipts, zero-alloc binary search when claims are already strictly
// increasing, and a sorted `(ClaimId, argument_index)` index otherwise.
enum ReceiptClaimLookup<'a> {
    Linear(&'a [CompletionReceipt]),
    DirectSorted(&'a [CompletionReceipt]),
    Indexed(Vec<(ClaimId, u32)>),
}

impl<'a> ReceiptClaimLookup<'a> {
    fn from_unique_receipts(receipts: &'a [CompletionReceipt]) -> Option<Self> {
        if receipts.len() <= LINEAR_CLAIM_THRESHOLD {
            for index in 1..receipts.len() {
                let claim = receipts[index].claim;
                if receipts[..index].iter().any(|prev| prev.claim == claim) {
                    return None;
                }
            }
            return Some(Self::Linear(receipts));
        }
        if receipts
            .windows(2)
            .all(|pair| pair[0].claim < pair[1].claim)
        {
            return Some(Self::DirectSorted(receipts));
        }
        let mut indexed: Vec<(ClaimId, u32)> = receipts
            .iter()
            .map(|receipt| (receipt.claim, receipt.argument_index))
            .collect();
        indexed.sort_unstable_by_key(|&(claim, _)| claim);
        if indexed.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
        Some(Self::Indexed(indexed))
    }

    #[inline]
    fn argument_index_for(&self, claim: ClaimId) -> Option<u32> {
        match self {
            Self::Linear(receipts) => receipts
                .iter()
                .find(|receipt| receipt.claim == claim)
                .map(|receipt| receipt.argument_index),
            Self::DirectSorted(receipts) => receipts
                .binary_search_by_key(&claim, |receipt| receipt.claim)
                .ok()
                .map(|idx| receipts[idx].argument_index),
            Self::Indexed(indexed) => indexed
                .binary_search_by_key(&claim, |&(candidate, _)| candidate)
                .ok()
                .map(|idx| indexed[idx].1),
        }
    }
}

pub fn completion_receipts_have_exact_custody(
    identities: &terminal_psi::TerminalIdentityTable,
    arguments: &[StructuralArgument],
    sources: &[CompletionClaimSource],
    receipts: &[CompletionReceipt],
) -> bool {
    if sources.is_empty() && receipts.is_empty() {
        return true;
    }
    if sources.windows(2).any(|pair| pair[0] >= pair[1]) {
        return false;
    }
    if !sources
        .iter()
        .all(|source| claim_source_is_canonical(source, identities))
    {
        return false;
    }
    if !source_claims_are_unique(sources) {
        return false;
    }

    if !receipts.windows(2).all(|pair| pair[0] < pair[1]) {
        return false;
    }
    let Some(receipt_lookup) = ReceiptClaimLookup::from_unique_receipts(receipts) else {
        return false;
    };

    // Both `sources` and `receipts` have unique claims, so every matching
    // `(argument_index, source.claim())` pair is distinct and must match the
    // unique receipt carrying that claim. Matching `receipts.len()` pairs proves
    // exact set equality without materializing `expected` or `actual` vectors.
    let mut matched_count = 0usize;
    for (index, argument) in arguments.iter().enumerate() {
        let Ok(argument_index) = u32::try_from(index) else {
            continue;
        };
        for source in sources {
            let matches = source.input() == argument.place
                && match &source.entry {
                    Some(entry) => argument.path.is_empty() || entry.path == argument.path,
                    None => true,
                };
            if matches {
                if receipt_lookup.argument_index_for(source.claim()) != Some(argument_index) {
                    return false;
                }
                matched_count += 1;
            }
        }
    }
    matched_count == receipts.len()
}

fn claim_source_is_canonical(
    source: &CompletionClaimSource,
    identities: &terminal_psi::TerminalIdentityTable,
) -> bool {
    let entry_is_canonical = source.entry.as_ref().is_none_or(|entry| {
        entry.claim == source.claim
            && entry.path.iter().all(|segment| {
            !matches!(segment, StructuralPathSegment::Field(identity) if *identity == terminal_psi::TerminalIdentityIndex::ABSENT)
        })
    });
    let content_is_canonical = source.content.as_ref().is_none_or(|content| {
        content.claim == source.claim
            && content.input.version == ContentPlaceVersion::Entry
            && !content.projections.is_empty()
            && !content
                .projections
                .windows(2)
                .any(|pair| pair[0] >= pair[1])
            && content.input.segments.iter().all(|segment| {
                !matches!(
                    segment,
                    ContentPlaceSegment::Case(identity)
                        | ContentPlaceSegment::Field(identity)
                        if identity.is_empty()
                )
            })
            && content.projections.iter().all(|projection| {
                projection.projection.projection_report_fingerprint != 0
                    && !projection.algebra.parameter.is_empty()
            })
    });
    let paired_sources_match =
        match (&source.entry, &source.content) {
            (Some(entry), Some(content)) => {
                entry.input == content.input.root
                    && entry.path.len() == content.input.segments.len()
                    && entry.path.iter().zip(&content.input.segments).all(
                        |(entry, content)| match (entry, content) {
                            (
                                StructuralPathSegment::Field(entry),
                                ContentPlaceSegment::Field(content),
                            ) => identities.text(*entry) == Some(content.as_str()),
                            (
                                StructuralPathSegment::FixedIndex(entry),
                                ContentPlaceSegment::FixedIndex(content),
                            ) => entry == content,
                            _ => false,
                        },
                    )
            }
            (Some(_), None) | (None, Some(_)) | (None, None) => true,
        };
    (source.entry.is_some() || source.content.is_some())
        && entry_is_canonical
        && content_is_canonical
        && paired_sources_match
}

#[cfg(test)]
mod tests;
