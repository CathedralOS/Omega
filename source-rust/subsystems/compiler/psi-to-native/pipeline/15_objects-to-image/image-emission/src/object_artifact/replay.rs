pub(crate) mod boundary {
    pub(crate) mod byte_sequence_custody {
        use machine_code::BoundarySettlementRecord;
        use target::{Architecture, NativeTarget, ObjectFormat};
        use target_vocabulary::BoundaryRealization;

        pub fn linux_write_line_custody_is_exact(
            target: NativeTarget,
            settlement: &BoundarySettlementRecord,
            function_bytes: Option<&[u8]>,
        ) -> bool {
            let BoundaryRealization::LinuxWriteLine(_) = settlement.realization else {
                return false;
            };
            let [custody] = settlement.byte_sequence_arguments.as_slice() else {
                return false;
            };
            if target.object_format != ObjectFormat::Elf
                || !matches!(
                    target.architecture,
                    Architecture::X86_64 | Architecture::Aarch64
                )
                || !settlement.scalar_arguments.is_empty()
                || !settlement.runtime_scalar_arguments.is_empty()
                || settlement.arguments.as_slice() != [custody.argument.clone()]
                || !custody.argument.path.is_empty()
                || !custody
                    .structural_type
                    .shape
                    .is_borrowed_view_byte_sequence()
                || !settlement.native_result.is_unit()
            {
                return false;
            }
            let layout = match target.architecture {
                Architecture::X86_64 => target_x86_64::write_line::layout(custody.bytes.len()),
                Architecture::Aarch64 => target_aarch64::write_line::layout(custody.bytes.len()),
            };
            let Some((data, total)) = layout else {
                return false;
            };
            if settlement.byte_count != total
                || custody.code_offset != settlement.code_offset
                || custody.code_byte_count != data.start
                || settlement.code_offset.checked_add(data.start) != Some(custody.data_offset)
                || custody.data_byte_count != data.len()
            {
                return false;
            }
            function_bytes.is_none_or(|function| {
                let Some(bytes) = settlement
                    .code_offset
                    .checked_add(total)
                    .and_then(|end| function.get(settlement.code_offset..end))
                else {
                    return false;
                };
                let literal = match target.architecture {
                    Architecture::X86_64 => target_x86_64::write_line::decode(bytes),
                    Architecture::Aarch64 => target_aarch64::write_line::decode(bytes),
                };
                literal == Some(custody.bytes.as_slice())
            })
        }
    }

    pub(crate) mod completion_receipts {
        use std::collections::BTreeSet;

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
            let execution_realization_pair_is_exact =
                match (settlement.execution, settlement.realization) {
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

        pub fn completion_receipts_have_exact_custody(
            identities: &terminal_psi::TerminalIdentityTable,
            arguments: &[StructuralArgument],
            sources: &[CompletionClaimSource],
            receipts: &[CompletionReceipt],
        ) -> bool {
            let mut source_claims = BTreeSet::<ClaimId>::new();
            if sources.windows(2).any(|pair| pair[0] >= pair[1])
                || sources.iter().any(|source| {
                    !source_claims.insert(source.claim())
                        || !claim_source_is_canonical(source, identities)
                })
            {
                return false;
            }

            let expected = arguments
                .iter()
                .enumerate()
                .flat_map(|(index, argument)| {
                    sources.iter().filter_map(move |source| {
                        let argument_index = u32::try_from(index).ok()?;
                        (source.input() == argument.place
                            && match &source.entry {
                                Some(source) => {
                                    argument.path.is_empty() || source.path == argument.path
                                }
                                None => true,
                            })
                        .then_some((argument_index, source.claim()))
                    })
                })
                .collect::<BTreeSet<_>>();
            let actual = receipts
                .iter()
                .map(|receipt| (receipt.argument_index, receipt.claim))
                .collect::<BTreeSet<_>>();
            let mut receipt_claims = BTreeSet::<ClaimId>::new();
            receipts.windows(2).all(|pair| pair[0] < pair[1])
                && receipts
                    .iter()
                    .all(|receipt| receipt_claims.insert(receipt.claim))
                && actual == expected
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
        mod tests {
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
                let provider_execution = machine_code::ProviderExecutionRecord::new(1, 2, 3, 4, 5)
                    .expect("provider execution");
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
                    execution: machine_code::BoundaryExecutionRecord::AdmittedProvider(
                        provider_execution,
                    ),
                    realization: target_vocabulary::BoundaryRealization::MetadataOnlyPort(
                        target_vocabulary::MetadataOnlyPortRealization {
                            effect_operation: semantic_vocabulary::OperationId::new(2)
                                .expect("effect operation"),
                            service: semantic_vocabulary::ServiceId::new(1).expect("service"),
                            port: 0x20,
                            value: 0x20,
                        },
                    ),
                    scalar_arguments: Vec::new(),
                    runtime_scalar_arguments: Vec::new(),
                    arguments,
                    byte_sequence_arguments: Vec::new(),
                    completion_claim_sources,
                    completion_receipts,
                    completion_provider_custody,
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
                    path: Vec::new(),
                }
            }

            fn argument(place: u64) -> StructuralArgument {
                StructuralArgument {
                    access: terminal_psi::StructuralAccess::Owned,
                    place: semantic_vocabulary::PlaceId::new(place).expect("place"),
                    path: Vec::new(),
                }
            }

            fn source(claim: u64, place: u64) -> CompletionClaimSource {
                let claim = ClaimId::new(claim).expect("claim");
                CompletionClaimSource {
                    claim,
                    entry: Some(terminal_psi::EntryClaim {
                        claim,
                        input: semantic_vocabulary::PlaceId::new(place).expect("place"),
                        path: Vec::new(),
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
                    path: vec![StructuralPathSegment::FixedIndex(2)],
                };
                let mut entry_projection = source(1, 1);
                entry_projection.entry.as_mut().unwrap().path =
                    vec![StructuralPathSegment::FixedIndex(1)];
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
                                domain: semantic_vocabulary::ContentDomainId::new(1)
                                    .expect("domain"),
                                projection_report_fingerprint: 7,
                            },
                            algebra: semantic_vocabulary::ContentAlgebra {
                                kind: semantic_vocabulary::ContentAlgebraKind::CountedQuantity,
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
                    path: vec![StructuralPathSegment::FixedIndex(1)],
                });
                assert!(completion_receipts_have_exact_custody(
                    &Default::default(),
                    &[argument(1)],
                    std::slice::from_ref(&combined),
                    &[receipt(1, 0)],
                ));
                combined.content.as_mut().unwrap().input.segments[0] =
                    ContentPlaceSegment::FixedIndex(2);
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
                invalid_argument.arguments[0].path = vec![StructuralPathSegment::Field(
                    terminal_psi::TerminalIdentityIndex(0),
                )];
                invalid_argument.completion_receipts[0].argument_index = 2;
                assert_eq!(
                    validate_completion_custody(&invalid_argument, &Default::default()),
                    Err(CompletionCustodyError::ArgumentPath)
                );

                let mut invalid_index = valid.clone();
                invalid_index.completion_receipts[0].argument_index = 2;
                assert_eq!(
                    validate_completion_custody(&invalid_index, &Default::default()),
                    Err(CompletionCustodyError::ReceiptArgumentIndex)
                );

                let mut invalid_receipt = valid.clone();
                invalid_receipt.completion_receipts[0].claim =
                    ClaimId::new(2).expect("other claim");
                assert_eq!(
                    validate_completion_custody(&invalid_receipt, &Default::default()),
                    Err(CompletionCustodyError::ReceiptCustody)
                );

                let mut invalid_provider = valid;
                invalid_provider.completion_provider_custody[0]
                    .provider_execution
                    .provider_plan_report_identity = 9;
                assert_eq!(
                    validate_completion_custody(&invalid_provider, &Default::default()),
                    Err(CompletionCustodyError::ProviderCustody)
                );

                let mut role_substitution = settlement(Vec::new(), Vec::new(), Vec::new());
                role_substitution.execution =
                    machine_code::BoundaryExecutionRecord::CompilerBuiltin(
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
            }
        }
    }

    pub(crate) mod result_placement {
        #[cfg(test)]
        use crate::object_artifact::test_support::structural_declaration;
        use semantic_vocabulary::{IntegerSign, ScalarType};

        pub(crate) fn hosted_read_byte_declaration_is_valid(
            declaration: &terminal_psi::StructuralTypeDeclaration,
        ) -> bool {
            let terminal_psi::StructuralTypeShape::Sum { cases } = &declaration.shape else {
                return false;
            };
            let [empty, byte] = cases.as_slice() else {
                return false;
            };
            let [field] = byte.fields.as_slice() else {
                return false;
            };
            empty.fields.is_empty()
                && declaration.identity != terminal_psi::TerminalIdentityIndex::ABSENT
                && empty.identity != terminal_psi::TerminalIdentityIndex::ABSENT
                && byte.identity != terminal_psi::TerminalIdentityIndex::ABSENT
                && field.identity != terminal_psi::TerminalIdentityIndex::ABSENT
                && empty.id < byte.id
                && empty.identity != byte.identity
                && !field.relevance.is_erased()
                && match field.field_type {
                    terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(integer)) => {
                        !integer.is_address()
                            && integer.sign() == IntegerSign::Signed
                            && integer.bits() == Some(32)
                    }
                    terminal_psi::StructuralFieldType::BoundedInteger(bounds) => {
                        let integer = bounds.integer_type();
                        !integer.is_address()
                            && integer.sign() == IntegerSign::Signed
                            && integer.bits() == Some(32)
                            && bounds.contains(semantic_vocabulary::IntegerValue::Signed(0))
                            && bounds.contains(semantic_vocabulary::IntegerValue::Signed(255))
                    }
                    _ => false,
                }
        }

        #[cfg(test)]
        pub(crate) fn test_byte_read_declaration(
            id: semantic_vocabulary::StructuralTypeId,
        ) -> terminal_psi::StructuralTypeDeclaration {
            structural_declaration(
                id,
                terminal_psi::TerminalIdentityIndex(1),
                terminal_psi::StructuralTypeShape::Sum {
                    cases: vec![
                        terminal_psi::StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                            identity: terminal_psi::TerminalIdentityIndex(2),
                            fields: vec![],
                        },
                        terminal_psi::StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: semantic_vocabulary::StructuralCaseId::new(2).unwrap(),
                            identity: terminal_psi::TerminalIdentityIndex(3),
                            fields: vec![terminal_psi::StructuralFieldDeclaration {
                                declaration_identity: Default::default(),
                                inline_carrier: None,
                                storage: None,
                                id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                                identity: terminal_psi::TerminalIdentityIndex(4),
                                relevance: terminal_psi::BindingRelevance::Relevant,
                                field_type: terminal_psi::StructuralFieldType::BoundedInteger(
                                    semantic_vocabulary::BoundedIntegerType::new(
                                        semantic_vocabulary::IntegerType::new(
                                            IntegerSign::Signed,
                                            32,
                                        )
                                        .unwrap(),
                                        semantic_vocabulary::IntegerValue::Signed(0),
                                        semantic_vocabulary::IntegerValue::Signed(255),
                                    )
                                    .unwrap(),
                                ),
                            }],
                        },
                    ],
                },
            )
        }

        #[cfg(test)]
        mod tests {
            use super::{hosted_read_byte_declaration_is_valid, test_byte_read_declaration};
            use semantic_vocabulary::StructuralTypeId;

            #[test]
            fn read_byte_declaration_requires_a_known_signed_32_field() {
                use semantic_vocabulary::{
                    IntegerSign, IntegerType, MachineId, ScalarType, ValueId, WidthParameter,
                };
                let mut declaration = test_byte_read_declaration(StructuralTypeId::new(3).unwrap());
                assert!(hosted_read_byte_declaration_is_valid(&declaration));
                let terminal_psi::StructuralTypeShape::Sum { cases } = &mut declaration.shape
                else {
                    unreachable!()
                };
                cases[1].fields[0].field_type = terminal_psi::StructuralFieldType::Scalar(
                    ScalarType::Integer(IntegerType::parameterized(
                        IntegerSign::Signed,
                        WidthParameter {
                            owner: MachineId::new(1).unwrap(),
                            value: ValueId::new(1).unwrap(),
                        },
                    )),
                );
                assert!(!hosted_read_byte_declaration_is_valid(&declaration));
            }

            #[test]
            fn read_byte_declaration_replay_rejects_noncanonical_case_and_field_custody() {
                let original = test_byte_read_declaration(StructuralTypeId::new(3).unwrap());
                for mutation in 0..8 {
                    let mut changed = original.clone();
                    let terminal_psi::StructuralTypeShape::Sum { cases } = &mut changed.shape
                    else {
                        unreachable!()
                    };
                    match mutation {
                        0 => changed.identity = terminal_psi::TerminalIdentityIndex(0),
                        1 => cases[0].identity = terminal_psi::TerminalIdentityIndex(0),
                        2 => cases[1].identity = terminal_psi::TerminalIdentityIndex(0),
                        3 => cases[1].fields[0].identity = terminal_psi::TerminalIdentityIndex(0),
                        4 => cases[1].id = cases[0].id,
                        5 => cases[0].id = semantic_vocabulary::StructuralCaseId::new(3).unwrap(),
                        6 => cases[1].identity = cases[0].identity,
                        7 => cases[1].fields[0].relevance = terminal_psi::BindingRelevance::Erased,
                        _ => unreachable!(),
                    }
                    assert!(
                        !hosted_read_byte_declaration_is_valid(&changed),
                        "mutation {mutation}"
                    );
                }
            }
        }
    }

    pub(crate) mod runtime_scalar_custody {
        use calling_conventions::{MachineRegister, ValueLocation, ValueShape};
        use machine_code::{
            BoundaryExecutionRecord, BoundarySettlementRecord,
            InternalUnitScalarArgumentSourceRecord,
        };
        use semantic_vocabulary::{IntegerSign, ScalarType};
        use target::{Architecture, NativeTarget};
        use target_vocabulary::CompilerBuiltinExecution;

        pub(crate) mod process_exit {
            use super::{
                Architecture, BoundaryExecutionRecord, BoundarySettlementRecord,
                CompilerBuiltinExecution, IntegerSign, InternalUnitScalarArgumentSourceRecord,
                MachineRegister, NativeTarget, ScalarType, ValueLocation,
            };
            pub(crate) fn decode(target: NativeTarget, bytes: &[u8]) -> Option<MachineRegister> {
                match target.architecture {
                    Architecture::X86_64 => {
                        target_x86_64::inspection::decode_x86_64_selected_hosted_exit_process_i32(
                            target, bytes,
                        )
                    }
                    Architecture::Aarch64 => {
                        target_aarch64::inspection::decode_aarch64_selected_hosted_exit_process_i32(
                            target, bytes,
                        )
                    }
                }
            }

            pub(crate) fn shape_is_exact(
                target: NativeTarget,
                settlement: &BoundarySettlementRecord,
            ) -> bool {
                let Some(argument) = super::single_i32_register_argument(settlement, None) else {
                    return false;
                };
                let InternalUnitScalarArgumentSourceRecord::SelectedProcessExit {
                    scalar_type, ..
                } = argument.source
                else {
                    return false;
                };
                let byte_count =
                    if target == NativeTarget::linux_x64() || target == NativeTarget::macos_x64() {
                        12
                    } else if target == NativeTarget::linux_arm64()
                        || target == NativeTarget::macos_arm64()
                    {
                        16
                    } else {
                        return false;
                    };
                matches!(scalar_type, ScalarType::Integer(integer) if integer.sign() == IntegerSign::Signed && integer.bits() == Some(32))
                    && settlement.execution
                        == BoundaryExecutionRecord::CompilerBuiltin(
                            CompilerBuiltinExecution::HostedExitProcessI32,
                        )
                    && matches!(
                        settlement.realization,
                        target_vocabulary::BoundaryRealization::HostedExitProcessI32(_)
                    )
                    && settlement.byte_count == byte_count
                    && super::settlement_carries_only_runtime_scalars(settlement)
            }

            pub(crate) fn bytes_are_exact(
                target: NativeTarget,
                settlement: &BoundarySettlementRecord,
                function_bytes: &[u8],
            ) -> bool {
                if !shape_is_exact(target, settlement) {
                    return false;
                }
                let Some(end) = settlement.code_offset.checked_add(settlement.byte_count) else {
                    return false;
                };
                let Some(bytes) = function_bytes.get(settlement.code_offset..end) else {
                    return false;
                };
                let Some(register) = decode(target, bytes) else {
                    return false;
                };
                settlement.runtime_scalar_arguments[0]
                    .placement
                    .locations
                    .as_slice()
                    == [ValueLocation::Register {
                        register,
                        value_byte_offset: 0,
                        byte_size: 4,
                    }]
            }
        }

        pub(crate) fn decode_selected_byte_output(
            target: NativeTarget,
            bytes: &[u8],
        ) -> Option<(MachineRegister, u32)> {
            if target == NativeTarget::linux_x64() || target == NativeTarget::macos_x64() {
                target_x86_64::inspection::decode_x86_64_selected_hosted_write_byte_i32(
                    target, bytes,
                )
            } else if target == NativeTarget::linux_arm64() || target == NativeTarget::macos_arm64()
            {
                target_aarch64::inspection::decode_aarch64_selected_hosted_write_byte_i32(
                    target, bytes,
                )
            } else {
                None
            }
        }

        pub(crate) fn selected_byte_output_bytes_are_exact(
            target: NativeTarget,
            settlement: &BoundarySettlementRecord,
            function_bytes: &[u8],
        ) -> bool {
            let [argument] = settlement.runtime_scalar_arguments.as_slice() else {
                return false;
            };
            let InternalUnitScalarArgumentSourceRecord::SelectedBoundary {
                scratch_byte_offset,
                ..
            } = argument.source
            else {
                return false;
            };
            let Some(end) = settlement.code_offset.checked_add(settlement.byte_count) else {
                return false;
            };
            let Some(bytes) = function_bytes.get(settlement.code_offset..end) else {
                return false;
            };
            let Some((register, offset)) = decode_selected_byte_output(target, bytes) else {
                return false;
            };
            selected_byte_output_shape_is_exact(target, settlement)
                && scratch_byte_offset == u64::from(offset)
                && argument.placement.locations.as_slice()
                    == [ValueLocation::Register {
                        register,
                        value_byte_offset: 0,
                        byte_size: 4,
                    }]
        }

        pub(crate) fn single_i32_register_argument(
            settlement: &BoundarySettlementRecord,
            expected_register: Option<MachineRegister>,
        ) -> Option<&machine_code::ForeignCallScalarArgumentRecord> {
            let [argument] = settlement.runtime_scalar_arguments.as_slice() else {
                return None;
            };
            (argument.parameter_index == 0
                && argument.code_offset == settlement.code_offset
                && argument.byte_count == settlement.byte_count
                && argument.placement.shape == ValueShape::integer(4, 4)
                && matches!(
                    argument.placement.locations.as_slice(),
                    [ValueLocation::Register {
                        register,
                        value_byte_offset: 0,
                        byte_size: 4,
                    }] if expected_register.is_none_or(|expected| *register == expected)
                ))
            .then_some(argument)
        }

        pub(crate) fn hosted_i32_argument(
            source: InternalUnitScalarArgumentSourceRecord,
            register: MachineRegister,
            code_offset: usize,
            byte_count: usize,
        ) -> machine_code::ForeignCallScalarArgumentRecord {
            machine_code::ForeignCallScalarArgumentRecord {
                parameter_index: 0,
                source,
                placement: calling_conventions::ValuePlacement {
                    shape: ValueShape::integer(4, 4),
                    locations: vec![ValueLocation::Register {
                        register,
                        value_byte_offset: 0,
                        byte_size: 4,
                    }],
                },
                code_offset,
                byte_count,
            }
        }

        pub(crate) fn settlement_carries_only_runtime_scalars(
            settlement: &BoundarySettlementRecord,
        ) -> bool {
            settlement.native_result.is_unit()
                && settlement.scalar_arguments.is_empty()
                && settlement.arguments.is_empty()
                && settlement.byte_sequence_arguments.is_empty()
                && settlement.completion_claim_sources.is_empty()
                && settlement.completion_receipts.is_empty()
                && settlement.completion_provider_custody.is_empty()
        }

        pub(crate) fn selected_byte_output_shape_is_exact(
            target: NativeTarget,
            settlement: &BoundarySettlementRecord,
        ) -> bool {
            let Some(argument) = single_i32_register_argument(settlement, None) else {
                return false;
            };
            let InternalUnitScalarArgumentSourceRecord::SelectedBoundary {
                scalar_type,
                scratch_byte_offset,
                ..
            } = argument.source
            else {
                return false;
            };
            let byte_count = if target == NativeTarget::linux_x64() {
                40
            } else if target == NativeTarget::macos_x64() {
                42
            } else if target == NativeTarget::linux_arm64() || target == NativeTarget::macos_arm64()
            {
                let Some(byte_count) = u32::try_from(scratch_byte_offset).ok().and_then(|home| {
                    target_aarch64::inspection::aarch64_hosted_write_byte_i32_byte_count(
                        target, home,
                    )
                }) else {
                    return false;
                };
                byte_count
            } else {
                return false;
            };
            matches!(scalar_type, ScalarType::Integer(integer) if integer.sign() == IntegerSign::Signed && integer.bits() == Some(32))
                && settlement.byte_count == byte_count
                && matches!(
                    settlement.execution,
                    BoundaryExecutionRecord::AdmittedProvider(_)
                        | BoundaryExecutionRecord::CompilerBuiltin(
                            CompilerBuiltinExecution::HostedWriteByteI32
                        )
                )
                && matches!(
                    settlement.realization,
                    target_vocabulary::BoundaryRealization::HostedWriteByteI32(_)
                )
                && settlement_carries_only_runtime_scalars(settlement)
        }

        #[cfg(test)]
        mod tests {
            use super::{MachineRegister, NativeTarget, decode_selected_byte_output};

            #[test]
            fn selected_hosted_output_decoder_binds_the_exact_operating_system() {
                let linux = [
                    0x3900_03e9_u32,
                    0xd280_0020,
                    0x9100_03e1,
                    0xd280_0022,
                    0xd280_0808,
                    0xd400_0001,
                    0xf100_001f,
                    0x5400_004c,
                    0xd420_0000,
                ];
                let macos = [
                    0x3900_03e9_u32,
                    0xd280_0020,
                    0x9100_03e1,
                    0xd280_0022,
                    0xd280_0090,
                    0xd400_1001,
                    0x5400_0062,
                    0xf100_041f,
                    0x5400_0040,
                    0xd420_0000,
                ];
                for (target, words) in [
                    (NativeTarget::linux_arm64(), linux.as_slice()),
                    (NativeTarget::macos_arm64(), macos.as_slice()),
                ] {
                    let bytes = words
                        .iter()
                        .flat_map(|word| word.to_le_bytes())
                        .collect::<Vec<_>>();
                    assert_eq!(
                        decode_selected_byte_output(target, &bytes),
                        Some((MachineRegister::Aarch64X(9), 0))
                    );
                    for wrong in [
                        NativeTarget::linux_x64(),
                        NativeTarget::windows_x64(),
                        if target == NativeTarget::linux_arm64() {
                            NativeTarget::macos_arm64()
                        } else {
                            NativeTarget::linux_arm64()
                        },
                    ] {
                        assert_eq!(
                            decode_selected_byte_output(wrong, &bytes),
                            None,
                            "wrong target {wrong:?}"
                        );
                    }
                }
            }
        }
    }
}
