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
    let execution_realization_pair_is_exact = match (settlement.execution, settlement.realization) {
        (
            machine_code::BoundaryExecutionRecord::AdmittedProvider(_),
            target_vocabulary::BoundaryRealization::HostedWriteByteI32(_),
        ) => true,
        (
            machine_code::BoundaryExecutionRecord::CompilerBuiltin(
                target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
            ),
            target_vocabulary::BoundaryRealization::HostedExitProcessI32(_),
        )
        | (
            machine_code::BoundaryExecutionRecord::CompilerBuiltin(
                target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32,
            ),
            target_vocabulary::BoundaryRealization::HostedWriteByteI32(_),
        )
        | (
            machine_code::BoundaryExecutionRecord::CompilerBuiltin(
                target_vocabulary::CompilerBuiltinExecution::HostedReadByte,
            ),
            target_vocabulary::BoundaryRealization::HostedReadByte(_),
        ) => true,
        (machine_code::BoundaryExecutionRecord::CompilerBuiltin(_), _)
        | (machine_code::BoundaryExecutionRecord::NativeBinding(_), _)
        | (
            _,
            target_vocabulary::BoundaryRealization::HostedExitProcessI32(_)
            | target_vocabulary::BoundaryRealization::HostedReadByte(_),
        ) => false,
        _ => true,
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

fn insert_unique_sorted<T: Ord>(values: &mut Vec<T>, value: T) -> bool {
    if values.last().is_none_or(|last| *last < value) {
        values.push(value);
        return true;
    }
    match values.binary_search(&value) {
        Ok(_) => false,
        Err(index) => {
            values.insert(index, value);
            true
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
    let mut seen_claims = Vec::<ClaimId>::with_capacity(sources.len().max(receipts.len()));
    if sources.windows(2).any(|pair| pair[0] >= pair[1])
        || sources.iter().any(|source| {
            !insert_unique_sorted(&mut seen_claims, source.claim())
                || !claim_source_is_canonical(source, identities)
        })
    {
        return false;
    }

    seen_claims.clear();
    if !receipts.windows(2).all(|pair| pair[0] < pair[1])
        || !receipts
            .iter()
            .all(|receipt| insert_unique_sorted(&mut seen_claims, receipt.claim))
    {
        return false;
    }

    let mut expected: Vec<(u32, ClaimId)> = arguments
        .iter()
        .enumerate()
        .flat_map(|(index, argument)| {
            sources.iter().filter_map(move |source| {
                let argument_index = u32::try_from(index).ok()?;
                (source.input() == argument.place
                    && match &source.entry {
                        Some(source) => argument.path.is_empty() || source.path == argument.path,
                        None => true,
                    })
                .then_some((argument_index, source.claim()))
            })
        })
        .collect();
    if !expected.is_sorted() {
        expected.sort_unstable();
    }
    expected.dedup();

    let mut actual: Vec<(u32, ClaimId)> = receipts
        .iter()
        .map(|receipt| (receipt.argument_index, receipt.claim))
        .collect();
    if !actual.is_sorted() {
        actual.sort_unstable();
    }
    actual.dedup();

    actual == expected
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
            _ => true,
        };
    (source.entry.is_some() || source.content.is_some())
        && entry_is_canonical
        && content_is_canonical
        && paired_sources_match
}

#[cfg(test)]
mod tests;
