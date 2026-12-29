// Unit tests for `completion_receipts`: covers claim-catalog bijection,
// validation error precedence, and all three `ReceiptClaimLookup` modes.

use super::{
    BoundarySettlementRecord, ClaimId, CompletionClaimSource, CompletionCustodyError,
    CompletionReceipt, ContentPlaceSegment, ContentPlaceVersion, StructuralArgument,
    StructuralPathSegment, completion_receipts_have_exact_custody,
    derive_completion_provider_custody, validate_completion_custody,
};

fn settlement(
    arguments: Vec<StructuralArgument>,
    completion_claim_sources: Vec<CompletionClaimSource>,
    completion_receipts: Vec<CompletionReceipt>,
) -> BoundarySettlementRecord {
    let provider_execution =
        machine_code::ProviderExecutionRecord::new(1, 2, 3, 4, 5).expect("provider execution");
    let completion_provider_custody = derive_completion_provider_custody(
        machine_code::BoundaryExecutionRecord::AdmittedProvider(provider_execution),
        &completion_claim_sources,
        &completion_receipts,
    )
    .unwrap_or_default();
    BoundarySettlementRecord {
        invocation_site: semantic_vocabulary::OperationId::new(1)
            .expect("operation")
            .into(),
        boundary: semantic_vocabulary::BoundaryMachineId::new(1).expect("boundary"),
        execution: machine_code::BoundaryExecutionRecord::AdmittedProvider(provider_execution),
        realization: target_vocabulary::BoundaryRealization::MetadataOnlyPort(
            target_vocabulary::MetadataOnlyPortRealization {
                effect_operation: semantic_vocabulary::OperationId::new(2)
                    .expect("effect operation"),
                service: semantic_vocabulary::ServiceId::new(1).expect("service"),
                port: 0x20,
                value: 0x20,
            },
        ),
        scalar_arguments: std::sync::Arc::from([]),
        runtime_scalar_arguments: std::sync::Arc::from([]),
        arguments: arguments.into(),
        byte_sequence_arguments: std::sync::Arc::from([]),
        completion_claim_sources: completion_claim_sources.into(),
        completion_receipts: completion_receipts.into(),
        completion_provider_custody: completion_provider_custody.into(),
        native_result: machine_code::BoundaryResultRecord::Unit,
        operation_ordinal: 1,
        code_offset: 0,
        byte_count: 0,
    }
}

fn receipt(claim: u64, argument_index: u32) -> CompletionReceipt {
    CompletionReceipt {
        claim: ClaimId::new(claim).expect("claim"),
        argument_index,
        path: Vec::new().into(),
    }
}

fn argument(place: u64) -> StructuralArgument {
    StructuralArgument {
        access: terminal_psi::StructuralAccess::Owned,
        place: semantic_vocabulary::PlaceId::new(place).expect("place"),
        path: Vec::new().into(),
    }
}

fn source(claim: u64, place: u64) -> CompletionClaimSource {
    let claim = ClaimId::new(claim).expect("claim");
    CompletionClaimSource {
        claim,
        entry: Some(terminal_psi::EntryClaim {
            claim,
            input: semantic_vocabulary::PlaceId::new(place).expect("place"),
            path: Vec::new().into(),
        }),
        content: None,
    }
}

#[test]
fn exact_completion_receipt_custody_replays_the_claim_catalog() {
    assert!(completion_receipts_have_exact_custody(
        &Default::default(),
        &[],
        &[],
        &[]
    ));
    assert!(completion_receipts_have_exact_custody(
        &Default::default(),
        &[argument(1)],
        &[source(1, 1)],
        &[receipt(1, 0)],
    ));
    assert!(completion_receipts_have_exact_custody(
        &Default::default(),
        &[argument(1), argument(2),],
        &[source(1, 2), source(2, 1),],
        &[receipt(1, 1), receipt(2, 0)]
    ));

    assert!(!completion_receipts_have_exact_custody(
        &Default::default(),
        &[argument(1), argument(2),],
        &[source(1, 2), source(2, 1)],
        &[receipt(2, 0), receipt(1, 1)]
    ));
    assert!(!completion_receipts_have_exact_custody(
        &Default::default(),
        &[argument(1), argument(2)],
        &[source(1, 1)],
        &[receipt(1, 0), receipt(1, 1)],
    ));
    assert!(!completion_receipts_have_exact_custody(
        &Default::default(),
        &[argument(1)],
        &[source(1, 1)],
        &[receipt(1, 0), receipt(1, 0)],
    ));
    assert!(!completion_receipts_have_exact_custody(
        &Default::default(),
        &[argument(1)],
        &[source(1, 1)],
        &[],
    ));

    let projected = StructuralArgument {
        access: terminal_psi::StructuralAccess::Owned,
        place: semantic_vocabulary::PlaceId::new(1).expect("place"),
        path: vec![StructuralPathSegment::FixedIndex(2)].into(),
    };
    let mut entry_projection = source(1, 1);
    entry_projection.entry.as_mut().unwrap().path =
        vec![StructuralPathSegment::FixedIndex(1)].into();
    assert!(!completion_receipts_have_exact_custody(
        &Default::default(),
        std::slice::from_ref(&projected),
        &[entry_projection],
        &[receipt(1, 0)],
    ));
    let claim = ClaimId::new(1).expect("claim");
    let content_root = CompletionClaimSource {
        claim,
        entry: None,
        content: Some(terminal_psi::ContentEntryClaim {
            claim,
            input: semantic_vocabulary::ContentStructuralPlace {
                version: ContentPlaceVersion::Entry,
                root: semantic_vocabulary::PlaceId::new(1).expect("place"),
                segments: vec![ContentPlaceSegment::FixedIndex(1)],
            },
            projections: vec![terminal_psi::ClaimContentProjection {
                projection: semantic_vocabulary::ContentProjectionIdentity {
                    domain: semantic_vocabulary::ContentDomainId::new(1).expect("domain"),
                    projection_report_fingerprint: 7,
                },
                algebra: semantic_vocabulary::ContentAlgebra {
                    kind: semantic_vocabulary::ContentAlgebraKind::Quantity,
                    parameter: "Bytes".into(),
                },
            }],
        }),
    };
    assert!(completion_receipts_have_exact_custody(
        &Default::default(),
        &[projected],
        std::slice::from_ref(&content_root),
        &[receipt(1, 0)],
    ));

    let mut combined = content_root;
    combined.entry = Some(terminal_psi::EntryClaim {
        claim,
        input: semantic_vocabulary::PlaceId::new(1).expect("place"),
        path: vec![StructuralPathSegment::FixedIndex(1)].into(),
    });
    assert!(completion_receipts_have_exact_custody(
        &Default::default(),
        &[argument(1)],
        std::slice::from_ref(&combined),
        &[receipt(1, 0)],
    ));
    combined.content.as_mut().unwrap().input.segments[0] = ContentPlaceSegment::FixedIndex(2);
    assert!(!completion_receipts_have_exact_custody(
        &Default::default(),
        &[argument(1)],
        &[combined],
        &[receipt(1, 0)],
    ));
}

#[test]
fn complete_custody_replay_preserves_validation_precedence() {
    let valid = settlement(vec![argument(1)], vec![source(1, 1)], vec![receipt(1, 0)]);
    assert_eq!(
        validate_completion_custody(&valid, &Default::default()),
        Ok(())
    );

    let mut invalid_argument = valid.clone();
    let mut arguments = invalid_argument.arguments.to_vec();
    arguments[0].path = vec![StructuralPathSegment::Field(
        terminal_psi::TerminalIdentityIndex(0),
    )]
    .into();
    invalid_argument.arguments = arguments.into();
    let mut receipts = invalid_argument.completion_receipts.to_vec();
    receipts[0].argument_index = 2;
    invalid_argument.completion_receipts = receipts.into();
    assert_eq!(
        validate_completion_custody(&invalid_argument, &Default::default()),
        Err(CompletionCustodyError::ArgumentPath)
    );

    let mut invalid_index = valid.clone();
    let mut receipts = invalid_index.completion_receipts.to_vec();
    receipts[0].argument_index = 2;
    invalid_index.completion_receipts = receipts.into();
    assert_eq!(
        validate_completion_custody(&invalid_index, &Default::default()),
        Err(CompletionCustodyError::ReceiptArgumentIndex)
    );

    let mut invalid_receipt = valid.clone();
    let mut receipts = invalid_receipt.completion_receipts.to_vec();
    receipts[0].claim = ClaimId::new(2).expect("other claim");
    invalid_receipt.completion_receipts = receipts.into();
    assert_eq!(
        validate_completion_custody(&invalid_receipt, &Default::default()),
        Err(CompletionCustodyError::ReceiptCustody)
    );

    let mut invalid_provider = valid;
    let mut custody = invalid_provider.completion_provider_custody.to_vec();
    custody[0].provider_execution.provider_plan_report_identity = 9;
    invalid_provider.completion_provider_custody = custody.into();
    assert_eq!(
        validate_completion_custody(&invalid_provider, &Default::default()),
        Err(CompletionCustodyError::ProviderCustody)
    );

    let mut role_substitution = settlement(Vec::new(), Vec::new(), Vec::new());
    role_substitution.execution = machine_code::BoundaryExecutionRecord::CompilerBuiltin(
        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
    );
    assert_eq!(
        validate_completion_custody(&role_substitution, &Default::default()),
        Err(CompletionCustodyError::ProviderCustody)
    );

    let mut provider_output = settlement(Vec::new(), Vec::new(), Vec::new());
    provider_output.realization =
        target_vocabulary::BoundaryRealization::HostedWriteByteI32(Default::default());
    assert_eq!(
        validate_completion_custody(&provider_output, &Default::default()),
        Ok(())
    );

    let mut reverse_role_substitution = provider_output;
    reverse_role_substitution.realization =
        target_vocabulary::BoundaryRealization::HostedExitProcessI32(Default::default());
    assert_eq!(
        validate_completion_custody(&reverse_role_substitution, &Default::default()),
        Err(CompletionCustodyError::ProviderCustody)
    );

    let mut builtin_mismatch = settlement(Vec::new(), Vec::new(), Vec::new());
    builtin_mismatch.execution = machine_code::BoundaryExecutionRecord::CompilerBuiltin(
        target_vocabulary::CompilerBuiltinExecution::ProgramImageRetainedSuffixStart,
    );
    builtin_mismatch.realization =
        target_vocabulary::BoundaryRealization::ProgramImageRetainedSuffixStart;
    assert_eq!(
        validate_completion_custody(&builtin_mismatch, &Default::default()),
        Err(CompletionCustodyError::ProviderCustody)
    );

    let mut builtin_write_exit_mismatch = settlement(Vec::new(), Vec::new(), Vec::new());
    builtin_write_exit_mismatch.execution = machine_code::BoundaryExecutionRecord::CompilerBuiltin(
        target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32,
    );
    builtin_write_exit_mismatch.realization =
        target_vocabulary::BoundaryRealization::HostedExitProcessI32(Default::default());
    assert_eq!(
        validate_completion_custody(&builtin_write_exit_mismatch, &Default::default()),
        Err(CompletionCustodyError::ProviderCustody)
    );
}

#[test]
fn large_claim_set_bijection_and_lookup_modes() {
    // 20 arguments, 20 sources, 20 receipts (> LINEAR_CLAIM_THRESHOLD = 8).
    let count = 20usize;
    let arguments: Vec<StructuralArgument> = (0..count).map(|i| argument(i as u64 + 1)).collect();
    let sources: Vec<CompletionClaimSource> = (0..count)
        .map(|i| source(i as u64 + 1, (count - i) as u64))
        .collect();
    let receipts: Vec<CompletionReceipt> = (0..count)
        .map(|i| receipt(i as u64 + 1, (count - 1 - i) as u32))
        .collect();
    assert!(matches!(
        super::ReceiptClaimLookup::from_unique_receipts(&receipts),
        Some(super::ReceiptClaimLookup::DirectSorted(_))
    ));
    assert!(completion_receipts_have_exact_custody(
        &Default::default(),
        &arguments,
        &sources,
        &receipts
    ));

    // Fail-closed: dropping one receipt breaks bijection.
    assert!(!completion_receipts_have_exact_custody(
        &Default::default(),
        &arguments,
        &sources,
        &receipts[..count - 1]
    ));

    // Fail-closed: two arguments sharing the same place cannot share one unique receipt claim.
    let mut dup_place_arguments = arguments.clone();
    dup_place_arguments[1] = argument(20);
    assert!(!completion_receipts_have_exact_custody(
        &Default::default(),
        &dup_place_arguments,
        &sources,
        &receipts
    ));

    // Indexed lookup path (> 8 receipts with non-monotonic claim ordering).
    let mut indexed_receipts = receipts.clone();
    indexed_receipts.reverse();
    assert!(matches!(
        super::ReceiptClaimLookup::from_unique_receipts(&indexed_receipts),
        Some(super::ReceiptClaimLookup::Indexed(_))
    ));
    // Duplicate claim fails closed in Indexed mode.
    indexed_receipts[10].claim = indexed_receipts[0].claim;
    assert!(super::ReceiptClaimLookup::from_unique_receipts(&indexed_receipts).is_none());
}
