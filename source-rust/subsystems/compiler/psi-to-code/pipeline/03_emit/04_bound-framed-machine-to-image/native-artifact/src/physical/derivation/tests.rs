// Unit tests for `derivation`: verifies occurrence identities, exact survivor-bijection coordinate validation, settlement identity hashing, and gap subjects.
use crate::NativeSelectedProviderPlanDigest;
use crate::physical::derivation::evidence::{
    PhysicalChildCoordinate, boundary_occurrence_identity, operator_occurrence_identity,
    physical_child_identity, validate_exact_physical_child_coordinates,
};
use crate::physical::derivation::settlement_identity::{
    admitted_provider_boundary_trait_settlement_identity, admitted_provider_settlement_identity,
};
use crate::physical::{
    NativeOptimizationProjection, NativePhysicalEvidenceGapSubject, NativePhysicalOccurrence,
    OptimizedBoundaryOccurrence, native_byte_span, native_optimization_projection,
    normalized_foreign_call_relocation, normalized_foreign_callback_relocation,
    optimized_boundary_occurrence, optimized_operator_occurrence,
};
use optimization_core::{
    NativeOptimizationProjectionIdentity, OptimizedBoundaryOccurrenceIdentity,
    OptimizedOperatorOccurrenceIdentity,
};
use semantic_vocabulary::{
    BoundaryMachineId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, OperationId,
    PlaceId, ScalarType, ServiceId, StructuralCaseId, StructuralTypeId, ValueId,
};
use target::NativeTarget;
use target_vocabulary::{
    BoundaryRealization, BoundaryScalarArgument, CompilerBuiltinExecution,
    NormalizedForeignCallMechanism, NormalizedForeignExecution, NormalizedSystemCallBinding,
    ProviderExecutionBinding, ProviderPlanReportIdentity,
};
use terminal_psi::{
    SemanticFingerprint, StructuralAccess, StructuralArgument, StructuralCaseDeclaration,
    StructuralMultiplicity, StructuralParameterDeclaration, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex, TerminalPsiIdentity,
    VocabularyMarker,
};

fn fixture_terminal(program_fingerprint: [u8; 32]) -> (TerminalPsiIdentity, MachineId) {
    (
        TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes(program_fingerprint),
        },
        MachineId::new(1).expect("machine"),
    )
}

fn fixture_occurrences() -> (
    TerminalPsiIdentity,
    crate::physical::OptimizedOperatorOccurrence,
    OptimizedBoundaryOccurrence,
) {
    let (terminal, machine) = fixture_terminal([19; 32]);
    let operator = optimized_operator_occurrence(
        terminal,
        machine,
        OperationId::new(2).expect("operator"),
        0,
        OptimizedOperatorOccurrenceIdentity::from_canonical_bytes(b"operator survivor"),
    );
    let boundary = optimized_boundary_occurrence(
        terminal,
        machine,
        OperationId::new(3).expect("boundary operation"),
        BoundaryMachineId::new(4).expect("boundary"),
        1,
        OptimizedBoundaryOccurrenceIdentity::from_canonical_bytes(b"boundary survivor"),
    );
    (terminal, operator, boundary)
}

fn physical_projection() -> NativeOptimizationProjection {
    let (terminal, operator, boundary) = fixture_occurrences();
    native_optimization_projection(
        terminal,
        vec![operator],
        vec![boundary],
        NativeOptimizationProjectionIdentity::from_canonical_bytes(b"physical projection"),
    )
}

fn exact_coordinates(projection: &NativeOptimizationProjection) -> [PhysicalChildCoordinate; 2] {
    [
        PhysicalChildCoordinate {
            projection: projection.identity(),
            occurrence: NativePhysicalOccurrence::Operator(
                projection.operator_occurrences()[0].identity(),
            ),
            parent_role: 1,
        },
        PhysicalChildCoordinate {
            projection: projection.identity(),
            occurrence: NativePhysicalOccurrence::Boundary(
                projection.boundary_occurrences()[0].identity(),
            ),
            parent_role: 2,
        },
    ]
}

fn provider_execution_binding(contract_fingerprint: u64) -> ProviderExecutionBinding {
    ProviderExecutionBinding::from_execution_record(
        ProviderPlanReportIdentity::new(7).unwrap(),
        11,
        13,
        17,
        contract_fingerprint,
    )
    .unwrap()
}

fn structural_sum_declaration(
    structural_type: StructuralTypeId,
    identity: u32,
    cases: Vec<StructuralCaseDeclaration>,
) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        id: structural_type,
        identity: TerminalIdentityIndex(identity),
        shape: StructuralTypeShape::Sum { cases },
    }
}

fn structural_parameter(
    place: u64,
    position: u32,
    access: StructuralAccess,
) -> StructuralParameterDeclaration {
    StructuralParameterDeclaration {
        place: PlaceId::new(place).unwrap(),
        position,
        structural_type: StructuralTypeId::new(40 + place).unwrap(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        access,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }
}

fn field_argument(place: u64, field_index: u32, access: StructuralAccess) -> StructuralArgument {
    StructuralArgument {
        place: PlaceId::new(place).unwrap(),
        path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(
            field_index,
        ))]
        .into(),
        access,
    }
}

fn hosted_exit_settlement_parent(
    occurrence: OptimizedBoundaryOccurrence,
    identity: [u8; 32],
) -> crate::PhysicalChildParent {
    crate::PhysicalChildParent::BoundaryTraitSettlement(crate::physical::BoundaryTraitSettlement {
        occurrence,
        requirement_identity: "Process::exit".into(),
        selected_supply: NativeSelectedProviderPlanDigest::from_digest([7; 32]).into(),
        target: NativeTarget::linux_x64(),
        role: crate::BoundaryTraitSettlementRole::CompilerBuiltin {
            catalog: crate::NativeCompilerBuiltinCatalogIdentity::HostedV1,
            execution: CompilerBuiltinExecution::HostedExitProcessI32,
            realization: BoundaryRealization::HostedExitProcessI32(Default::default()),
            scalar_argument: Some(crate::CompilerBuiltinScalarArgument::Immediate(
                BoundaryScalarArgument {
                    source_value: ValueId::new(45).unwrap(),
                    scalar_type: ScalarType::Integer(
                        IntegerType::new(IntegerSign::Signed, 32).unwrap(),
                    ),
                    immediate: IntegerValue::Signed(0),
                    destination: calling_conventions::MachineRegister::X86Rdi,
                },
            )),
            result: crate::CompilerBuiltinResult::Unit,
        },
        identity,
    })
}

fn unowned_port_effect_subject(
    machine: MachineId,
    boundary: OptimizedBoundaryOccurrence,
    byte_count: usize,
) -> NativePhysicalEvidenceGapSubject {
    NativePhysicalEvidenceGapSubject::UnownedPortEffect {
        machine,
        psi_operation: boundary.operation().expect("ordinary boundary operation"),
        service: ServiceId::new(5).expect("service"),
        port: 7,
        value: 9,
        operation_ordinal: 1,
        code_offset: 2,
        byte_count,
    }
}

fn cleanup_call_site_subject(machine: MachineId) -> NativePhysicalEvidenceGapSubject {
    NativePhysicalEvidenceGapSubject::ForeignCallSiteOwner {
        machine,
        owner: target_vocabulary::CallSiteOwner::CleanupAction {
            edge: EdgeId::new(11).expect("edge"),
            action_ordinal: 2,
        },
    }
}

#[test]
fn reference_projection_identity_is_distinct_from_owned_paths() {
    let identity = |path: &[StructuralPathSegment]| {
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(b"");
        crate::physical::derivation::hashing::hash_structural_path(&mut digest, path);
        digest.finish()
    };
    let reference = identity(&[StructuralPathSegment::Referent]);
    assert_ne!(reference, identity(&[]));
    assert_ne!(
        reference,
        identity(&[StructuralPathSegment::Field(TerminalIdentityIndex(1))])
    );
    assert_ne!(reference, identity(&[StructuralPathSegment::FixedIndex(3)]));
}

#[test]
fn equal_boundary_requirements_at_distinct_operations_have_distinct_occurrences() {
    let (terminal, machine) = fixture_terminal([7; 32]);
    let boundary = BoundaryMachineId::new(2).expect("boundary");
    let first = boundary_occurrence_identity(
        terminal,
        machine,
        OperationId::new(3).expect("first operation"),
        boundary,
        0,
    );
    let second = boundary_occurrence_identity(
        terminal,
        machine,
        OperationId::new(4).expect("second operation"),
        boundary,
        1,
    );
    assert_ne!(first, second);
}

#[test]
fn physical_cleanup_identity_keeps_edge_action_and_call_family() {
    use crate::physical::derivation::hashing::hash_call_site_owner;
    use crate::physical::identity_bytes::append_boundary_occurrence_identity;
    use semantic_vocabulary::InvocationSite;

    let (_, machine) = fixture_terminal([7; 32]);
    let boundary = BoundaryMachineId::new(2).unwrap();
    let edge = EdgeId::new(7).unwrap();
    let sites = [
        InvocationSite::Cleanup {
            edge,
            action_ordinal: 0,
        },
        InvocationSite::Cleanup {
            edge,
            action_ordinal: 1,
        },
        InvocationSite::Cleanup {
            edge: EdgeId::new(8).unwrap(),
            action_ordinal: 0,
        },
        InvocationSite::Operation(OperationId::new(7).unwrap()),
        InvocationSite::ExternalCompletion(edge),
        InvocationSite::InvokeNoNormal(edge),
    ];
    let encoded: Vec<_> = sites
        .into_iter()
        .map(|site| {
            let mut bytes = Vec::new();
            append_boundary_occurrence_identity(&mut bytes, machine, site, boundary, 3);
            let mut digest =
                crate::digest_encoder::DomainDigestEncoder::new(b"cleanup-owner-control");
            hash_call_site_owner(&mut digest, &site.into());
            (bytes, digest.finish())
        })
        .collect();
    for (index, (bytes, digest)) in encoded.iter().enumerate() {
        for (other_bytes, other_digest) in &encoded[index + 1..] {
            assert_ne!(bytes, other_bytes);
            assert_ne!(digest, other_digest);
        }
    }
}

#[test]
fn operator_occurrence_identity_binds_exact_terminal_operation() {
    let (terminal, machine) = fixture_terminal([11; 32]);
    let first = operator_occurrence_identity(
        terminal,
        machine,
        OperationId::new(3).expect("first operation"),
        0,
    );
    let second = operator_occurrence_identity(
        terminal,
        machine,
        OperationId::new(4).expect("second operation"),
        1,
    );
    assert_ne!(first, second);
}

#[test]
fn physical_children_require_an_exact_survivor_bijection() {
    let projection = physical_projection();
    let [operator, boundary] = exact_coordinates(&projection);
    assert!(validate_exact_physical_child_coordinates(&projection, [operator, boundary]).is_ok());

    let padded = PhysicalChildCoordinate {
        projection: projection.identity(),
        occurrence: NativePhysicalOccurrence::Operator(
            OptimizedOperatorOccurrenceIdentity::from_canonical_bytes(b"stale occurrence"),
        ),
        parent_role: 1,
    };
    let detached = PhysicalChildCoordinate {
        projection: NativeOptimizationProjectionIdentity::from_canonical_bytes(
            b"detached projection",
        ),
        ..operator
    };
    let role_swapped = PhysicalChildCoordinate {
        parent_role: 2,
        ..operator
    };
    for (coords, expected_error) in [
        (
            vec![operator],
            "native physical evidence does not cover the exact surviving occurrence set",
        ),
        (
            vec![operator, operator, boundary],
            "native physical evidence contains duplicate optimized occurrences",
        ),
        (
            vec![operator, boundary, padded],
            "native physical child swapped or substituted its semantic parent role",
        ),
        (
            vec![detached, boundary],
            "native physical child is detached from its optimized projection",
        ),
        (
            vec![role_swapped, boundary],
            "native physical child swapped or substituted its semantic parent role",
        ),
    ] {
        assert_eq!(
            validate_exact_physical_child_coordinates(&projection, coords),
            Err(expected_error)
        );
    }
}

#[test]
fn structural_boundary_settlement_identity_binds_the_complete_result_declaration() {
    use semantic_vocabulary::{BoundedIntegerType, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
        StructuralOperationResult,
    };

    let integer = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let structural_type = StructuralTypeId::new(1).unwrap();
    let original = machine_code::BoundaryStructuralResultRecord {
        defining_operation: OperationId::new(3).unwrap(),
        result: StructuralOperationResult {
            qualification_establishments: Vec::new().into(),
            place: PlaceId::new(1).unwrap(),
            structural_type,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            claims: Vec::new().into(),
        },
        declaration: structural_sum_declaration(
            structural_type,
            2,
            vec![
                StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(3),
                    fields: Vec::new(),
                },
                StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(2).unwrap(),
                    identity: TerminalIdentityIndex(4),
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        storage: None,
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(5),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::BoundedInteger(std::sync::Arc::new(
                            BoundedIntegerType::new(
                                integer,
                                IntegerValue::Signed(0),
                                IntegerValue::Signed(255),
                            )
                            .unwrap(),
                        )),
                    }],
                },
            ],
        ),
        layout: calling_conventions::evaluate_conventional_sum_layout(
            &[],
            &[
                Vec::new(),
                vec![calling_conventions::ValueShape::integer(4, 4)],
            ],
        )
        .unwrap(),
        home_byte_offset: 16,
    };
    let identity = |result: &machine_code::BoundaryStructuralResultRecord| {
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
            b"omega.d41-boundary-structural-result.test\0",
        );
        super::hashing::hash_boundary_structural_result(&mut digest, result).unwrap();
        digest.finish()
    };
    let expected = identity(&original);
    for mutation in 0..7 {
        let mut changed = original.clone();
        let StructuralTypeShape::Sum { cases } = &mut changed.declaration.shape else {
            panic!("sum")
        };
        match mutation {
            0 => changed.declaration.identity = TerminalIdentityIndex(991),
            1 => cases[1].identity = TerminalIdentityIndex(992),
            2 => cases[1].id = StructuralCaseId::new(3).unwrap(),
            3 => cases[1].fields[0].identity = TerminalIdentityIndex(993),
            4 => cases[1].fields[0].id = StructuralFieldId::new(2).unwrap(),
            5 => {
                cases[1].fields[0].field_type =
                    StructuralFieldType::BoundedInteger(std::sync::Arc::new(
                        BoundedIntegerType::new(
                            integer,
                            IntegerValue::Signed(-1),
                            IntegerValue::Signed(256),
                        )
                        .unwrap(),
                    ))
            }
            _ => {
                cases[1].fields[0].field_type =
                    StructuralFieldType::Scalar(ScalarType::Integer(integer))
            }
        }
        assert_eq!(
            changed.layout, original.layout,
            "unchanged layout cannot mask semantic drift"
        );
        assert_ne!(
            identity(&changed),
            expected,
            "declaration mutation {mutation}"
        );
    }
}

#[test]
fn admitted_provider_settlement_identity_binds_the_complete_retained_row() {
    use semantic_vocabulary::ClaimId;
    use target_vocabulary::{ClaimCompletionOnlyRealization, MetadataOnlyPortRealization};
    use terminal_psi::{CompletionReceipt, EntryClaim};

    let projection = physical_projection();
    let occurrence = &projection.boundary_occurrences()[0];
    let record = machine_code::ProviderExecutionRecord::new(7, 11, 13, 17, 19).unwrap();
    let execution = provider_execution_binding(19);
    let claim = ClaimId::new(23).unwrap();
    let argument = field_argument(29, 6, StructuralAccess::Owned);
    let source = target_vocabulary::CompletionClaimSource {
        claim,
        entry: Some(EntryClaim {
            claim,
            input: argument.place,
            path: Vec::new().into(),
        }),
        content: None,
    };
    let receipt = CompletionReceipt {
        claim,
        argument_index: 0,
        path: Vec::new().into(),
    };
    let u8_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let byte_sequence = machine_code::BoundaryByteSequenceArgumentRecord {
        argument: argument.clone(),
        literal_operation: OperationId::new(47).unwrap(),
        structural_type: structural_sum_declaration(
            StructuralTypeId::new(73).unwrap(),
            7,
            vec![StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: StructuralCaseId::new(1).unwrap(),
                identity: TerminalIdentityIndex(7),
                fields: Vec::new(),
            }],
        ),
        bytes: std::sync::Arc::from(b"payload".as_slice()),
        code_offset: 9,
        code_byte_count: 3,
        data_offset: 4,
        data_byte_count: 7,
    };
    let scalar_result =
        machine_code::BoundaryResultRecord::Scalar(machine_code::BoundaryScalarResultRecord {
            value: ValueId::new(67).unwrap(),
            scalar_type: u8_type,
            placement: calling_conventions::ValuePlacement {
                shape: calling_conventions::ValueShape::integer(1, 1),
                locations: vec![calling_conventions::ValueLocation::Register {
                    register: calling_conventions::MachineRegister::X86Rax,
                    value_byte_offset: 0,
                    byte_size: 1,
                }],
            },
            return_edge: EdgeId::new(71).unwrap(),
        });
    let completion = machine_code::BoundarySettlementRecord {
        invocation_site: OperationId::new(41).unwrap().into(),
        boundary: BoundaryMachineId::new(43).unwrap(),
        execution: machine_code::BoundaryExecutionRecord::AdmittedProvider(record),
        realization: BoundaryRealization::ClaimCompletionOnly(ClaimCompletionOnlyRealization),
        scalar_arguments: std::sync::Arc::from([]),
        runtime_scalar_arguments: std::sync::Arc::from([]),
        arguments: std::sync::Arc::from([argument.clone()]),
        byte_sequence_arguments: std::sync::Arc::from([byte_sequence]),
        completion_claim_sources: std::sync::Arc::from([source.clone()]),
        completion_receipts: std::sync::Arc::from([receipt.clone()]),
        completion_provider_custody: std::sync::Arc::from([
            machine_code::CompletionProviderCustodyBinding {
                source: source.clone(),
                receipt,
                provider_execution: record,
            },
        ]),
        native_result: machine_code::BoundaryResultRecord::Unit,
        operation_ordinal: 5,
        code_offset: 8,
        byte_count: 0,
    };
    let derive = |occ: &OptimizedBoundaryOccurrence,
                  requirement: &str,
                  plan_byte: u8,
                  target: NativeTarget,
                  exec: ProviderExecutionBinding,
                  settlement: &machine_code::BoundarySettlementRecord,
                  port_effect: Option<&machine_code::PortEffectRecord>| {
        admitted_provider_settlement_identity(
            occ,
            requirement,
            NativeSelectedProviderPlanDigest::from_digest([plan_byte; 32]),
            target,
            exec,
            settlement,
            port_effect,
        )
        .unwrap()
    };
    let identity = |settlement: &machine_code::BoundarySettlementRecord,
                    port_effect: Option<&machine_code::PortEffectRecord>,
                    exec: ProviderExecutionBinding| {
        derive(
            occurrence,
            "Extent::complete",
            7,
            NativeTarget::linux_x64(),
            exec,
            settlement,
            port_effect,
        )
    };
    let expected = identity(&completion, None, execution);

    for mutation in 0..22 {
        let mut changed = completion.clone();
        match mutation {
            0 => changed.invocation_site = OperationId::new(53).unwrap().into(),
            1 => changed.boundary = BoundaryMachineId::new(59).unwrap(),
            2 => {
                changed.execution = machine_code::BoundaryExecutionRecord::AdmittedProvider(
                    machine_code::ProviderExecutionRecord::new(7, 11, 13, 17, 23).unwrap(),
                )
            }
            3 => {
                changed.execution = machine_code::BoundaryExecutionRecord::CompilerBuiltin(
                    CompilerBuiltinExecution::HostedWriteByteI32,
                )
            }
            4 => {
                changed.realization =
                    BoundaryRealization::MetadataOnlyPort(MetadataOnlyPortRealization {
                        effect_operation: OperationId::new(40).unwrap(),
                        service: ServiceId::new(3).unwrap(),
                        port: 0x3f8,
                        value: 0x51,
                    })
            }
            5 => {
                changed.scalar_arguments = vec![BoundaryScalarArgument {
                    source_value: ValueId::new(31).unwrap(),
                    scalar_type: u8_type,
                    immediate: IntegerValue::Unsigned(7),
                    destination: calling_conventions::MachineRegister::X86Rdi,
                }]
                .into();
            }
            6 => {
                changed.runtime_scalar_arguments =
                    vec![machine_code::ForeignCallScalarArgumentRecord {
                        parameter_index: 0,
                        source: machine_code::InternalUnitScalarArgumentSourceRecord::SelectedProcessExit {
                            source_value: ValueId::new(37).unwrap(),
                            scalar_type: ScalarType::Integer(
                                IntegerType::new(IntegerSign::Signed, 32).unwrap(),
                            ),
                            instruction: selected_instructions::SelectedInstructionId(41),
                        },
                        placement: calling_conventions::ValuePlacement {
                            shape: calling_conventions::ValueShape::integer(4, 4),
                            locations: vec![calling_conventions::ValueLocation::Register {
                                register: calling_conventions::MachineRegister::X86Rax,
                                value_byte_offset: 0,
                                byte_size: 4,
                            }],
                        },
                        code_offset: 2,
                        byte_count: 4,
                    }]
                    .into();
            }
            7 => {
                let mut rows = changed.arguments.to_vec();
                rows[0].access = StructuralAccess::SharedBorrow;
                changed.arguments = rows.into();
            }
            8 => {
                let mut rows = changed.arguments.to_vec();
                rows.push(argument.clone());
                changed.arguments = rows.into();
            }
            9 => {
                let mut rows = changed.byte_sequence_arguments.to_vec();
                rows[0].bytes = std::sync::Arc::from(b"other".as_slice());
                changed.byte_sequence_arguments = rows.into();
            }
            10 => {
                let mut rows = changed.byte_sequence_arguments.to_vec();
                rows[0].data_byte_count += 1;
                changed.byte_sequence_arguments = rows.into();
            }
            11 => {
                let mut rows = changed.completion_claim_sources.to_vec();
                rows[0].entry = None;
                changed.completion_claim_sources = rows.into();
            }
            12 => {
                let mut rows = changed.completion_claim_sources.to_vec();
                rows.push(source.clone());
                changed.completion_claim_sources = rows.into();
            }
            13 => {
                let mut rows = changed.completion_receipts.to_vec();
                rows[0].argument_index = 1;
                changed.completion_receipts = rows.into();
            }
            14 => {
                let mut rows = changed.completion_receipts.to_vec();
                rows.push(CompletionReceipt {
                    claim: ClaimId::new(61).unwrap(),
                    argument_index: 1,
                    path: Vec::new().into(),
                });
                changed.completion_receipts = rows.into();
            }
            15 => {
                let mut rows = changed.completion_provider_custody.to_vec();
                rows[0]
                    .provider_execution
                    .boundary_contract_report_fingerprint = 23;
                changed.completion_provider_custody = rows.into();
            }
            16 => {
                let mut rows = changed.completion_provider_custody.to_vec();
                rows[0].receipt.argument_index = 7;
                changed.completion_provider_custody = rows.into();
            }
            17 => changed.native_result = scalar_result.clone(),
            18 => changed.operation_ordinal += 1,
            19 => changed.code_offset += 1,
            20 => changed.byte_count += 1,
            _ => changed.completion_provider_custody = std::sync::Arc::from([]),
        }
        assert_ne!(
            identity(&changed, None, execution),
            expected,
            "settlement mutation {mutation}"
        );
    }

    let other_occurrence = optimized_boundary_occurrence(
        occurrence.terminal(),
        occurrence.machine(),
        OperationId::new(9).unwrap(),
        occurrence.boundary(),
        occurrence.operation_ordinal(),
        OptimizedBoundaryOccurrenceIdentity::from_canonical_bytes(b"other occurrence"),
    );
    for (mutation, changed) in [
        derive(
            &other_occurrence,
            "Extent::complete",
            7,
            NativeTarget::linux_x64(),
            execution,
            &completion,
            None,
        ),
        derive(
            occurrence,
            "Extent::other",
            7,
            NativeTarget::linux_x64(),
            execution,
            &completion,
            None,
        ),
        derive(
            occurrence,
            "Extent::complete",
            8,
            NativeTarget::linux_x64(),
            execution,
            &completion,
            None,
        ),
        derive(
            occurrence,
            "Extent::complete",
            7,
            NativeTarget::windows_x64(),
            execution,
            &completion,
            None,
        ),
        identity(&completion, None, provider_execution_binding(29)),
    ]
    .into_iter()
    .enumerate()
    {
        assert_ne!(changed, expected, "binding input mutation {mutation}");
    }

    let port_effect = machine_code::PortEffectRecord {
        psi_operation: OperationId::new(40).unwrap(),
        service: ServiceId::new(3).unwrap(),
        port: 0x3f8,
        value: 0x51,
        operation_ordinal: 4,
        code_offset: 6,
        byte_count: 2,
    };
    let port = machine_code::BoundarySettlementRecord {
        realization: BoundaryRealization::MetadataOnlyPort(MetadataOnlyPortRealization {
            effect_operation: OperationId::new(40).unwrap(),
            service: ServiceId::new(3).unwrap(),
            port: 0x3f8,
            value: 0x51,
        }),
        scalar_arguments: std::sync::Arc::from([]),
        runtime_scalar_arguments: std::sync::Arc::from([]),
        arguments: std::sync::Arc::from([]),
        byte_sequence_arguments: std::sync::Arc::from([]),
        completion_claim_sources: std::sync::Arc::from([]),
        completion_receipts: std::sync::Arc::from([]),
        completion_provider_custody: std::sync::Arc::from([]),
        ..completion.clone()
    };
    let port_expected = identity(&port, Some(&port_effect), execution);
    assert_ne!(port_expected, identity(&port, None, execution));
    for mutation in 0..7 {
        let mut changed = port_effect.clone();
        match mutation {
            0 => changed.psi_operation = OperationId::new(43).unwrap(),
            1 => changed.service = ServiceId::new(5).unwrap(),
            2 => changed.port += 1,
            3 => changed.value += 1,
            4 => changed.operation_ordinal += 1,
            5 => changed.code_offset += 1,
            _ => changed.byte_count += 1,
        }
        assert_ne!(
            identity(&port, Some(&changed), execution),
            port_expected,
            "port-effect mutation {mutation}"
        );
    }
    for mutation in 0..4 {
        let mut changed = port.clone();
        let BoundaryRealization::MetadataOnlyPort(realization) = &mut changed.realization else {
            panic!("metadata-only port settlement")
        };
        match mutation {
            0 => realization.effect_operation = OperationId::new(43).unwrap(),
            1 => realization.service = ServiceId::new(5).unwrap(),
            2 => realization.port += 1,
            _ => realization.value += 1,
        }
        assert_ne!(
            identity(&changed, Some(&port_effect), execution),
            port_expected,
            "metadata-port realization mutation {mutation}"
        );
    }
}

#[test]
fn normalized_foreign_structural_signature_requires_the_exact_admitted_lane() {
    use calling_conventions::{MachineRegister, ValueLocation, ValuePlacement, ValueShape};
    use semantic_vocabulary::StructuralDomainId;
    use terminal_psi::{BoundaryParameterKind, StructuralPathQualification};

    use crate::physical::derivation::foreign_calls::normalized_foreign_structural_parameter_shapes;

    fn operand_binding(
        placements: &[ValuePlacement],
    ) -> target_vocabulary::NormalizedForeignCallBinding {
        let mut boundary_entry_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
            calling_conventions::CallingPolicy::LinuxSyscallX86_64,
            &calling_conventions::CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .expect("empty test boundary plan")
        .plan()
        .clone();
        boundary_entry_plan.call.parameters = placements.to_vec();
        target_vocabulary::NormalizedForeignCallBinding {
            boundary_entry_plan,
            mechanism: NormalizedForeignCallMechanism::SystemCall(NormalizedSystemCallBinding {
                target: target::TargetProfile::LinuxX64,
                number: 0,
                requirement_identity: "test-only::operand-view".into(),
                execution: NormalizedForeignExecution::ProviderPlan {
                    report: 7,
                    commitment: [7; 32],
                },
            }),
        }
    }

    let pointer = ValueShape::integer(8, 8);
    let caller_parameters = vec![
        structural_parameter(101, 0, StructuralAccess::SharedBorrow),
        structural_parameter(102, 1, StructuralAccess::MutableBorrow),
    ];
    let parameters = vec![
        structural_parameter(201, 0, StructuralAccess::SharedBorrow),
        structural_parameter(202, 1, StructuralAccess::MutableBorrow),
    ];
    let arguments = vec![
        field_argument(101, 0, StructuralAccess::SharedBorrow),
        field_argument(102, 0, StructuralAccess::MutableBorrow),
    ];
    let reg_placement = |register: MachineRegister, size: u16| ValuePlacement {
        shape: ValueShape::integer(u32::from(size), size),
        locations: vec![ValueLocation::Register {
            register,
            value_byte_offset: 0,
            byte_size: u32::from(size),
        }],
    };
    let placements = vec![
        reg_placement(MachineRegister::X86Rdi, 8),
        reg_placement(MachineRegister::X86Rsi, 8),
    ];
    let signature = |args: &[StructuralArgument],
                     params: &[StructuralParameterDeclaration],
                     locs: &[ValuePlacement]| {
        let binding = operand_binding(locs);
        normalized_foreign_structural_parameter_shapes(
            args,
            params,
            &caller_parameters,
            &vec![BoundaryParameterKind::Structural; params.len()],
            false,
            &binding.operand_placements(),
            pointer,
        )
    };
    const OCCURRENCE_ERR: &str =
        "normalized foreign D41 child changed its structural call occurrence";
    const CUSTODY_ERR: &str = "normalized foreign D41 child changed its structural call custody";

    assert_eq!(
        signature(&arguments, &parameters, &placements),
        Ok(Some(vec![pointer, pointer]))
    );
    assert_eq!(signature(&[], &[], &[]), Ok(Some(Vec::new())));
    assert_eq!(
        signature(&arguments[..1], &parameters, &placements),
        Err(OCCURRENCE_ERR)
    );
    assert_eq!(
        signature(&[], &parameters, &placements),
        Err(OCCURRENCE_ERR)
    );
    assert_eq!(
        signature(&arguments, &parameters, &placements[..1]),
        Err(CUSTODY_ERR)
    );

    let mut duplicated = parameters.clone();
    duplicated[1].position = 0;
    assert_eq!(
        signature(&arguments, &duplicated, &placements),
        Err(OCCURRENCE_ERR)
    );
    let mut padded = placements.clone();
    padded.push(reg_placement(MachineRegister::X86Rdx, 8));
    assert_eq!(
        signature(&arguments, &parameters, &padded),
        Err(CUSTODY_ERR)
    );
    let mut substituted = arguments.clone();
    substituted[0].access = StructuralAccess::MutableBorrow;
    assert_eq!(
        signature(&substituted, &parameters, &placements),
        Err(OCCURRENCE_ERR)
    );
    let mut narrow = placements.clone();
    narrow[0] = reg_placement(MachineRegister::X86Rdi, 4);
    assert_eq!(
        signature(&arguments, &parameters, &narrow),
        Err(CUSTODY_ERR)
    );
    let mut indirect = placements.clone();
    indirect[0].locations = vec![ValueLocation::Indirect {
        pointer: calling_conventions::IndirectPointerLocation::Register(MachineRegister::X86Rdi),
        copy_stack_byte_offset: None,
        byte_size: 8,
        alignment: 8,
    }];
    assert_eq!(
        signature(&arguments, &parameters, &indirect),
        Err(CUSTODY_ERR)
    );
    let mut swapped_positions = parameters.clone();
    swapped_positions[0].position = 1;
    swapped_positions[1].position = 0;
    assert_eq!(
        signature(&arguments, &swapped_positions, &placements),
        Err(OCCURRENCE_ERR)
    );
    let mut swapped_arguments = arguments.clone();
    swapped_arguments.swap(0, 1);
    assert_eq!(
        signature(&swapped_arguments, &parameters, &placements),
        Err(OCCURRENCE_ERR)
    );

    let interleaved_order = [
        BoundaryParameterKind::Scalar,
        BoundaryParameterKind::Structural,
        BoundaryParameterKind::Scalar,
        BoundaryParameterKind::Structural,
    ];
    let mut interleaved_placements = vec![
        narrow[0].clone(),
        placements[0].clone(),
        narrow[0].clone(),
        placements[1].clone(),
    ];
    let eval_with_order =
        |order: &[BoundaryParameterKind], has_result: bool, locs: &[ValuePlacement]| {
            normalized_foreign_structural_parameter_shapes(
                &arguments,
                &parameters,
                &caller_parameters,
                order,
                has_result,
                &operand_binding(locs).operand_placements(),
                pointer,
            )
        };
    assert_eq!(
        eval_with_order(&interleaved_order, false, &interleaved_placements),
        Ok(Some(vec![pointer, pointer]))
    );
    interleaved_placements.swap(0, 1);
    assert!(eval_with_order(&interleaved_order, false, &interleaved_placements).is_err());
    assert_eq!(
        eval_with_order(&[BoundaryParameterKind::Structural; 2], true, &placements),
        Ok(None)
    );

    let owned_parameters = vec![
        structural_parameter(201, 0, StructuralAccess::Owned),
        structural_parameter(202, 1, StructuralAccess::Owned),
    ];
    let owned_arguments = vec![
        field_argument(101, 0, StructuralAccess::Owned),
        field_argument(102, 0, StructuralAccess::Owned),
    ];
    assert_eq!(
        signature(&owned_arguments, &owned_parameters, &placements),
        Ok(None)
    );
    let mut affine = parameters.clone();
    affine[0].multiplicity = StructuralMultiplicity::Affine;
    assert_eq!(signature(&arguments, &affine, &placements), Ok(None));

    let mut qualified = parameters.clone();
    qualified[0]
        .qualifications
        .push(StructuralDomainId::new(3).unwrap());
    let mut projected_qualified = parameters.clone();
    projected_qualified[0]
        .projected_qualifications
        .push(StructuralPathQualification {
            path: [StructuralPathSegment::Field(TerminalIdentityIndex(6))].into(),
            domain: StructuralDomainId::new(5).unwrap(),
        });
    for qualified_params in [&qualified, &projected_qualified] {
        assert_eq!(
            signature(&arguments, qualified_params, &placements),
            Ok(Some(vec![pointer, pointer]))
        );
        assert_eq!(
            signature(&arguments, qualified_params, &narrow),
            Err(CUSTODY_ERR)
        );
    }
    let mut indexed = arguments.clone();
    indexed[0].path.push(StructuralPathSegment::FixedIndex(0));
    let mut root_path = arguments.clone();
    root_path[0].path.clear();
    let mut foreign_root = arguments.clone();
    foreign_root[0].place = PlaceId::new(999).unwrap();
    for unsupported in [&indexed, &root_path, &foreign_root] {
        assert_eq!(signature(unsupported, &parameters, &placements), Ok(None));
    }
}

#[test]
fn normalized_foreign_parent_identity_binds_the_structural_call_custody() {
    use semantic_vocabulary::StructuralDomainId;
    use terminal_psi::StructuralPathQualification;

    let projection = physical_projection();
    let occurrence = &projection.boundary_occurrences()[0];
    let execution = provider_execution_binding(19);
    let pe_locator = |export: &[u8]| {
        target::normalize_foreign_locator(
            target::ForeignLocatorCandidate::PeByName {
                library: b"kernel32.dll".to_vec(),
                export: export.to_vec(),
            },
            target::TargetProfile::WindowsX64,
        )
        .expect("valid normalized Windows import")
    };
    let locator = pe_locator(b"ReadFile");
    let mechanism = |locator: &target::NormalizedForeignLocator, admission: [u8; 32]| {
        let commitment =
            provider_stack_contribution::SameStackProviderPlanCommitment::from_digest(admission);
        let identities = terminal_psi::TerminalIdentityTable::from(vec![
            String::new(),
            "Input::read".to_owned(),
        ]);
        let requirement_index = identities
            .index_of("Input::read")
            .expect("test requirement identity must intern");
        let contribution = provider_stack_contribution::admit_same_stack_contribution(
            provider_stack_contribution::SameStackContributionAdmissionCandidate {
                provider_plan_report_identity: 7,
                provider_plan_commitment: commitment,
                requirement_identity: requirement_index,
                receipt: provider_stack_contribution::SameStackContributionAdmissionReceiptId::from_normalized_identity(3)
                    .unwrap(),
                bytes: 64,
                alignment: 16,
            },
            7,
            commitment,
            requirement_index,
        )
        .unwrap();
        NormalizedForeignCallMechanism::Import {
            locator: locator.clone(),
            same_stack_contribution: contribution,
        }
    };
    let structural_parameters = vec![
        structural_parameter(201, 0, StructuralAccess::SharedBorrow),
        structural_parameter(202, 1, StructuralAccess::MutableBorrow),
    ];
    let structural_arguments = vec![
        field_argument(101, 8, StructuralAccess::SharedBorrow),
        field_argument(102, 9, StructuralAccess::MutableBorrow),
    ];
    let derive = |occ: &OptimizedBoundaryOccurrence,
                  requirement: &str,
                  plan_byte: u8,
                  target: NativeTarget,
                  exec: ProviderExecutionBinding,
                  boundary_plan_digest: [u8; 32],
                  mech: &NormalizedForeignCallMechanism,
                  args: &[StructuralArgument],
                  params: &[StructuralParameterDeclaration]| {
        admitted_provider_boundary_trait_settlement_identity(
            occ,
            requirement,
            NativeSelectedProviderPlanDigest::from_digest([plan_byte; 32]).into(),
            target,
            exec.into(),
            boundary_plan_digest,
            mech,
            args,
            params,
        )
    };
    let default_mech = mechanism(&locator, [11; 32]);
    let identity = |args: &[StructuralArgument], params: &[StructuralParameterDeclaration]| {
        derive(
            occurrence,
            "Input::read",
            7,
            NativeTarget::linux_x64(),
            execution,
            [9; 32],
            &default_mech,
            args,
            params,
        )
    };
    let expected = identity(&structural_arguments, &structural_parameters);
    assert_ne!(expected, identity(&[], &[]));

    for mutation in 0..6 {
        let mut changed = structural_arguments.clone();
        match mutation {
            0 => changed[0].place = PlaceId::new(103).unwrap(),
            1 => {
                changed[0].path =
                    vec![StructuralPathSegment::Field(TerminalIdentityIndex(10))].into()
            }
            2 => changed[0].access = StructuralAccess::Owned,
            3 => changed[0].path.push(StructuralPathSegment::FixedIndex(0)),
            4 => changed.swap(0, 1),
            _ => {
                changed.pop();
            }
        }
        assert_ne!(
            identity(&changed, &structural_parameters),
            expected,
            "structural argument mutation {mutation}"
        );
    }

    for mutation in [0, 2, 3, 4, 5, 6, 7] {
        let mut changed = structural_parameters.clone();
        match mutation {
            0 => changed[0].position = 7,
            2 => changed[0].structural_type = StructuralTypeId::new(91).unwrap(),
            3 => changed[0].multiplicity = StructuralMultiplicity::Affine,
            4 => changed[0].access = StructuralAccess::Owned,
            5 => changed[0]
                .qualifications
                .push(StructuralDomainId::new(3).unwrap()),
            6 => changed[0]
                .projected_qualifications
                .push(StructuralPathQualification {
                    path: [StructuralPathSegment::Field(TerminalIdentityIndex(6))].into(),
                    domain: StructuralDomainId::new(5).unwrap(),
                }),
            _ => changed[0].place = PlaceId::new(203).unwrap(),
        }
        assert_ne!(
            identity(&structural_arguments, &changed),
            expected,
            "structural parameter mutation {mutation}"
        );
    }

    let other_occurrence = optimized_boundary_occurrence(
        occurrence.terminal(),
        occurrence.machine(),
        OperationId::new(9).unwrap(),
        occurrence.boundary(),
        occurrence.operation_ordinal(),
        OptimizedBoundaryOccurrenceIdentity::from_canonical_bytes(b"other occurrence"),
    );
    let other_admission = mechanism(&locator, [12; 32]);
    let write_file_mech = mechanism(&pe_locator(b"WriteFile"), [11; 32]);
    for (mutation, changed) in [
        derive(
            &other_occurrence,
            "Input::read",
            7,
            NativeTarget::linux_x64(),
            execution,
            [9; 32],
            &default_mech,
            &structural_arguments,
            &structural_parameters,
        ),
        derive(
            occurrence,
            "Input::other",
            7,
            NativeTarget::linux_x64(),
            execution,
            [9; 32],
            &default_mech,
            &structural_arguments,
            &structural_parameters,
        ),
        derive(
            occurrence,
            "Input::read",
            8,
            NativeTarget::linux_x64(),
            execution,
            [9; 32],
            &default_mech,
            &structural_arguments,
            &structural_parameters,
        ),
        derive(
            occurrence,
            "Input::read",
            7,
            NativeTarget::windows_x64(),
            execution,
            [9; 32],
            &default_mech,
            &structural_arguments,
            &structural_parameters,
        ),
        derive(
            occurrence,
            "Input::read",
            7,
            NativeTarget::linux_x64(),
            provider_execution_binding(29),
            [9; 32],
            &default_mech,
            &structural_arguments,
            &structural_parameters,
        ),
        derive(
            occurrence,
            "Input::read",
            7,
            NativeTarget::linux_x64(),
            execution,
            [10; 32],
            &default_mech,
            &structural_arguments,
            &structural_parameters,
        ),
        derive(
            occurrence,
            "Input::read",
            7,
            NativeTarget::linux_x64(),
            execution,
            [9; 32],
            &other_admission,
            &structural_arguments,
            &structural_parameters,
        ),
        derive(
            occurrence,
            "Input::read",
            7,
            NativeTarget::linux_x64(),
            execution,
            [9; 32],
            &write_file_mech,
            &structural_arguments,
            &structural_parameters,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        assert_ne!(changed, expected, "binding input mutation {mutation}");
    }

    let kernel = NormalizedSystemCallBinding {
        target: target::TargetProfile::LinuxX64,
        number: 0,
        requirement_identity: "Input::read".into(),
        execution: NormalizedForeignExecution::ProviderPlan {
            report: 7,
            commitment: [7; 32],
        },
    };
    let kernel_identity = |kernel| {
        derive(
            occurrence,
            "Input::read",
            7,
            NativeTarget::linux_x64(),
            execution,
            [9; 32],
            &NormalizedForeignCallMechanism::SystemCall(kernel),
            &structural_arguments,
            &structural_parameters,
        )
    };
    let kernel_expected = kernel_identity(kernel.clone());
    assert_ne!(
        kernel_expected, expected,
        "import and kernel roles are distinct"
    );
    for mutation in 0..5 {
        let mut changed = kernel.clone();
        match mutation {
            0 => changed.target = target::TargetProfile::LinuxArm64,
            1 => changed.number = 211,
            2 => changed.requirement_identity = "Input::other".into(),
            3 => {
                if let NormalizedForeignExecution::ProviderPlan { report, .. } =
                    &mut changed.execution
                {
                    *report += 1;
                }
            }
            _ => {
                if let NormalizedForeignExecution::ProviderPlan { commitment, .. } =
                    &mut changed.execution
                {
                    commitment[0] ^= 1;
                }
            }
        }
        assert_ne!(
            kernel_expected,
            kernel_identity(changed),
            "kernel mutation {mutation}"
        );
    }
}

#[test]
fn physical_child_identity_binds_every_retained_field() {
    use boundary_applications::{
        BoundaryApplicationRealization, BoundaryApplicationRealizationCompanion,
        TerminalBoundaryApplicationRealizations,
    };
    use terminal_psi::{
        BoundaryApplication, BoundaryOperatorRequirement, NominalDeclarationIdentity,
        TerminalBoundaryApplicationDemand, TerminalBoundaryApplicationDemands,
    };

    use crate::{PhysicalChildParent, PhysicalRelocationDisposition};

    let (terminal, machine) = fixture_terminal([7; 32]);
    let operation = OperationId::new(41).expect("operation");
    let demands = TerminalBoundaryApplicationDemands::new(
        terminal,
        vec![TerminalBoundaryApplicationDemand::new(
            operation,
            BoundaryOperatorRequirement::new(
                NominalDeclarationIdentity::new(TerminalIdentityIndex(13)),
                std::sync::Arc::from("operator::call()->u64"),
                None,
            )
            .unwrap(),
            BoundaryApplication::Empty,
        )],
    )
    .unwrap();
    let coverage_parent = |selected_plan_digest: [u8; 32]| {
        let realizations = TerminalBoundaryApplicationRealizations::new(
            &demands,
            vec![
                BoundaryApplicationRealizationCompanion::new(
                    operation,
                    selected_plan_digest,
                    BoundaryApplicationRealization::NongenericCheckedBody {
                        realization_machine: NominalDeclarationIdentity::new(
                            TerminalIdentityIndex(14),
                        ),
                        realization_state: NominalDeclarationIdentity::new(TerminalIdentityIndex(
                            15,
                        )),
                        realization_contract_commitment: [3; 32],
                    },
                )
                .unwrap(),
            ],
        )
        .unwrap();
        let mut references = realizations.coverage_references(&demands).unwrap();
        let [reference] = references.as_mut_slice() else {
            panic!("one D29 coverage reference")
        };
        PhysicalChildParent::OperatorApplicationCoverage(*reference)
    };
    let settlement_occurrence = optimized_boundary_occurrence(
        terminal,
        machine,
        OperationId::new(43).expect("boundary operation"),
        BoundaryMachineId::new(44).expect("boundary"),
        0,
        OptimizedBoundaryOccurrenceIdentity::from_canonical_bytes(
            b"boundary settlement occurrence",
        ),
    );

    let parent = coverage_parent([5; 32]);
    let projection = physical_projection().identity();
    let occurrence = NativePhysicalOccurrence::Operator(
        physical_projection().operator_occurrences()[0].identity(),
    );
    let machine_span = native_byte_span(8, 5);
    let object_span = native_byte_span(104, 5);
    let final_image_span = native_byte_span(232, 5);
    struct ChildCase {
        parent: PhysicalChildParent,
        projection: NativeOptimizationProjectionIdentity,
        occurrence: NativePhysicalOccurrence,
        spans: [crate::NativeByteSpan; 3],
        digests: [[u8; 32]; 3],
        relocation: PhysicalRelocationDisposition,
    }
    let baseline_case = || ChildCase {
        parent: parent.clone(),
        projection,
        occurrence,
        spans: [machine_span, object_span, final_image_span],
        digests: [[0xA1; 32], [0xA2; 32], [0xA3; 32]],
        relocation: PhysicalRelocationDisposition::ResolvedInternalCall,
    };
    let compute = |case: &ChildCase| {
        physical_child_identity(
            &case.parent,
            case.projection,
            case.occurrence,
            &[case.spans[0]],
            &[case.spans[1]],
            &[case.spans[2]],
            case.digests[0],
            case.digests[1],
            case.digests[2],
            &case.relocation,
        )
    };
    let expected = compute(&baseline_case());

    // Linking moves only final-image coordinates; producer and object spans
    // remain in the private body's own namespace.
    let seal = |image_text_offset| {
        super::evidence::PhysicalChildPlacement {
            projection,
            image_text_offset,
            seal_digests: true,
        }
        .seal(
            parent.clone(),
            occurrence,
            vec![machine_span],
            vec![object_span],
            [0xA2; 32],
            [0xA3; 32],
            PhysicalRelocationDisposition::ResolvedInternalCall,
        )
    };
    let linked = seal(512).unwrap();
    let linked_span = native_byte_span(616, 5);
    assert_eq!(linked.machine_spans(), &[machine_span]);
    assert_eq!(linked.object_spans(), &[object_span]);
    assert_eq!(linked.final_image_spans(), &[linked_span]);
    let mut linked_case = baseline_case();
    linked_case.spans[2] = linked_span;
    linked_case.digests[0] = [0xA2; 32];
    assert_eq!(linked.identity(), &compute(&linked_case));
    assert!(seal(usize::MAX).is_err());

    for mutation in 0..15 {
        let mut case = baseline_case();
        match mutation {
            0 => case.parent = coverage_parent([6; 32]),
            1 => {
                case.parent =
                    hosted_exit_settlement_parent(settlement_occurrence, parent.identity())
            }
            2 => {
                case.projection = NativeOptimizationProjectionIdentity::from_canonical_bytes(
                    b"detached projection",
                )
            }
            3 => {
                case.occurrence = NativePhysicalOccurrence::Boundary(
                    OptimizedBoundaryOccurrenceIdentity::from_bytes(occurrence.identity()),
                )
            }
            4 => {
                case.occurrence = NativePhysicalOccurrence::Operator(
                    OptimizedOperatorOccurrenceIdentity::from_canonical_bytes(b"stale occurrence"),
                )
            }
            5 => case.spans[0] = native_byte_span(9, 5),
            6 => case.spans[0] = native_byte_span(8, 6),
            7 => case.spans[1] = native_byte_span(105, 5),
            8 => case.spans[1] = native_byte_span(104, 6),
            9 => case.spans[2] = native_byte_span(233, 5),
            10 => case.spans[2] = native_byte_span(232, 6),
            11 => case.digests[0] = [0xB1; 32],
            12 => case.digests[1] = [0xB2; 32],
            13 => case.digests[2] = [0xB3; 32],
            _ => case.relocation = PhysicalRelocationDisposition::DirectInstructionBytes,
        }
        assert_ne!(compute(&case), expected, "child field mutation {mutation}");
    }
}

#[test]
fn physical_child_identity_binds_the_normalized_foreign_relocation() {
    use function_identity::MachineFunctionIdentity;
    use native_object::{ObjectSymbolHandle, RelocationKind, RelocationOrigin};

    use crate::{NormalizedForeignCallbackRelocations, PhysicalRelocationDisposition};

    let projection = physical_projection();
    let parent = hosted_exit_settlement_parent(projection.boundary_occurrences()[0], [21; 32]);
    let occurrence =
        NativePhysicalOccurrence::Boundary(projection.boundary_occurrences()[0].identity());
    let callback_relocation = |offset: usize| {
        normalized_foreign_callback_relocation(
            ObjectSymbolHandle::from_arena_index(17),
            RelocationOrigin::Materialization {
                object_symbol_handle: ObjectSymbolHandle::from_arena_index(19),
            },
            offset,
            4,
            0,
            RelocationKind::X86_64Relative32,
        )
    };
    struct RelocationCase {
        locator_identity: [u8; 32],
        boundary_plan_identity: [u8; 32],
        object_symbol: ObjectSymbolHandle,
        origin: RelocationOrigin,
        offset: usize,
        byte_width: usize,
        addend: i64,
        kind: RelocationKind,
        callback: Option<NormalizedForeignCallbackRelocations>,
        final_image_symbol_identity: [u8; 32],
    }
    let baseline = || RelocationCase {
        locator_identity: [9; 32],
        boundary_plan_identity: [11; 32],
        object_symbol: ObjectSymbolHandle::from_arena_index(3),
        origin: RelocationOrigin::SemanticOperation {
            function_symbol_handle: ObjectSymbolHandle::from_arena_index(5),
            operation_identity: 7,
        },
        offset: 13,
        byte_width: 4,
        addend: -4,
        kind: RelocationKind::X86_64Relative32,
        callback: Some(NormalizedForeignCallbackRelocations::X86_64Relative32 {
            callback_function: MachineFunctionIdentity::default(),
            relocation: callback_relocation(23),
        }),
        final_image_symbol_identity: [29; 32],
    };
    let child_identity = |case: RelocationCase| {
        let relocation = PhysicalRelocationDisposition::UnresolvedNormalizedForeignCall(
            normalized_foreign_call_relocation(
                case.locator_identity,
                case.boundary_plan_identity,
                case.object_symbol,
                case.origin,
                case.offset,
                case.byte_width,
                case.addend,
                case.kind,
                case.callback.into_iter().collect(),
                case.final_image_symbol_identity,
            ),
        );
        physical_child_identity(
            &parent,
            projection.identity(),
            occurrence,
            &[native_byte_span(8, 5)],
            &[native_byte_span(104, 5)],
            &[native_byte_span(232, 5)],
            [0xA1; 32],
            [0xA2; 32],
            [0xA3; 32],
            &relocation,
        )
    };
    let expected = child_identity(baseline());

    for mutation in 0..16 {
        let mut case = baseline();
        match mutation {
            0 => case.locator_identity = [10; 32],
            1 => case.boundary_plan_identity = [12; 32],
            2 => case.object_symbol = ObjectSymbolHandle::from_arena_index(4),
            3 => case.object_symbol = ObjectSymbolHandle::from_parts(3, 2),
            4 => {
                case.origin = RelocationOrigin::SemanticOperation {
                    function_symbol_handle: ObjectSymbolHandle::from_arena_index(5),
                    operation_identity: 8,
                }
            }
            5 => {
                case.origin = RelocationOrigin::SemanticEdge {
                    function_symbol_handle: ObjectSymbolHandle::from_arena_index(5),
                    edge_identity: 7,
                }
            }
            6 => {
                case.origin = RelocationOrigin::SemanticOperation {
                    function_symbol_handle: ObjectSymbolHandle::from_arena_index(6),
                    operation_identity: 7,
                }
            }
            7 => case.offset = 14,
            8 => case.byte_width = 8,
            9 => case.addend = -8,
            10 => case.kind = RelocationKind::Aarch64Branch26,
            11 => case.callback = None,
            12 => {
                case.callback = Some(NormalizedForeignCallbackRelocations::Aarch64PageAddress {
                    callback_function: MachineFunctionIdentity::default(),
                    page: callback_relocation(23),
                    page_offset: callback_relocation(23),
                })
            }
            13 => {
                case.callback = Some(NormalizedForeignCallbackRelocations::X86_64Relative32 {
                    callback_function: MachineFunctionIdentity::callback_thunk(
                        fixture_terminal([1; 32]).0,
                        0,
                    )
                    .unwrap(),
                    relocation: callback_relocation(23),
                })
            }
            14 => {
                case.callback = Some(NormalizedForeignCallbackRelocations::X86_64Relative32 {
                    callback_function: MachineFunctionIdentity::default(),
                    relocation: callback_relocation(24),
                })
            }
            _ => case.final_image_symbol_identity = [30; 32],
        }
        assert_ne!(
            child_identity(case),
            expected,
            "relocation custody mutation {mutation}"
        );
    }
}

#[test]
fn physical_child_coordinates_reject_repeated_and_cross_role_occurrences() {
    let (terminal, operator, boundary) = fixture_occurrences();
    let repeated = native_optimization_projection(
        terminal,
        vec![operator, operator],
        vec![boundary],
        NativeOptimizationProjectionIdentity::from_canonical_bytes(b"repeated projection"),
    );
    assert_eq!(
        validate_exact_physical_child_coordinates(&repeated, Vec::new()),
        Err("native physical evidence projection repeats an optimized occurrence")
    );

    let projection = physical_projection();
    let [operator_coordinate, boundary_coordinate] = exact_coordinates(&projection);
    let substituted = PhysicalChildCoordinate {
        projection: projection.identity(),
        occurrence: NativePhysicalOccurrence::Operator(
            OptimizedOperatorOccurrenceIdentity::from_bytes(
                projection.boundary_occurrences()[0].identity().bytes(),
            ),
        ),
        parent_role: 1,
    };
    let swapped = PhysicalChildCoordinate {
        parent_role: 1,
        ..boundary_coordinate
    };
    for (coords, expected_error) in [
        (
            vec![
                operator_coordinate,
                boundary_coordinate,
                boundary_coordinate,
            ],
            "native physical evidence contains duplicate optimized occurrences",
        ),
        (
            vec![operator_coordinate, boundary_coordinate, substituted],
            "native physical child swapped or substituted its semantic parent role",
        ),
        (
            vec![operator_coordinate, swapped],
            "native physical child swapped or substituted its semantic parent role",
        ),
    ] {
        assert_eq!(
            validate_exact_physical_child_coordinates(&projection, coords),
            Err(expected_error)
        );
    }
}

#[test]
fn physical_evidence_gap_identity_binds_the_exact_subject() {
    use crate::physical::derivation::hashing::physical_evidence_gap_identity;
    use target_vocabulary::CallSiteOwner;

    let projection = physical_projection();
    let boundary = projection.boundary_occurrences()[0];
    let operator = projection.operator_occurrences()[0];
    let machine = MachineId::new(9).expect("machine");

    let subjects = [
        cleanup_call_site_subject(machine),
        NativePhysicalEvidenceGapSubject::UnsupportedSettlementRealization {
            occurrence: boundary,
        },
        NativePhysicalEvidenceGapSubject::UnsupportedNormalizedForeignCall {
            occurrence: boundary,
        },
        NativePhysicalEvidenceGapSubject::UnrealizedBoundaryOccurrence {
            occurrence: boundary,
        },
        NativePhysicalEvidenceGapSubject::UnsupportedOperatorSpan {
            occurrence: operator,
        },
        unowned_port_effect_subject(machine, boundary, 3),
        NativePhysicalEvidenceGapSubject::UncoveredPrivateFunction {
            function: function_identity::MachineFunctionIdentity::callback_thunk(
                projection.terminal(),
                0,
            )
            .expect("private function"),
        },
        NativePhysicalEvidenceGapSubject::UncoveredPrivateFunction {
            function: function_identity::MachineFunctionIdentity::callback_thunk(
                projection.terminal(),
                1,
            )
            .expect("different private function"),
        },
    ];
    for subject in &subjects {
        assert_eq!(
            physical_evidence_gap_identity(subject),
            physical_evidence_gap_identity(subject)
        );
    }
    for (left_index, left) in subjects.iter().enumerate() {
        for (right_index, right) in subjects.iter().enumerate() {
            if left_index != right_index {
                assert_ne!(
                    physical_evidence_gap_identity(left),
                    physical_evidence_gap_identity(right),
                    "subjects {left_index} and {right_index} must not collide"
                );
            }
        }
    }
    assert_ne!(
        physical_evidence_gap_identity(&subjects[5]),
        physical_evidence_gap_identity(&unowned_port_effect_subject(machine, boundary, 4))
    );
    let other_owner = NativePhysicalEvidenceGapSubject::ForeignCallSiteOwner {
        machine,
        owner: CallSiteOwner::Operation(OperationId::new(13).expect("operation")),
    };
    assert_ne!(
        physical_evidence_gap_identity(&subjects[0]),
        physical_evidence_gap_identity(&other_owner)
    );
}

#[test]
fn physical_evidence_gap_names_the_blocking_occurrence() {
    use crate::physical::derivation::hashing::physical_evidence_gap_identity;
    use crate::physical::native_physical_evidence_gap;

    let projection = physical_projection();
    let boundary = projection.boundary_occurrences()[0];
    let operator = projection.operator_occurrences()[0];
    let machine = MachineId::new(9).expect("machine");

    let gap =
        |subject| native_physical_evidence_gap(subject, physical_evidence_gap_identity(&subject));
    assert_eq!(
        gap(
            NativePhysicalEvidenceGapSubject::UnsupportedSettlementRealization {
                occurrence: boundary,
            },
        )
        .occurrence(),
        Some(NativePhysicalOccurrence::Boundary(boundary.identity()))
    );
    assert_eq!(
        gap(NativePhysicalEvidenceGapSubject::UnsupportedOperatorSpan {
            occurrence: operator,
        })
        .occurrence(),
        Some(NativePhysicalOccurrence::Operator(operator.identity()))
    );
    assert_eq!(gap(cleanup_call_site_subject(machine)).occurrence(), None);
    assert_eq!(
        gap(unowned_port_effect_subject(machine, boundary, 3)).occurrence(),
        None
    );
}
