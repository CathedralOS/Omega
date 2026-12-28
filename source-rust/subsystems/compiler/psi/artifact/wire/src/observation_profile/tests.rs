// Round-trip, wire-tampering, and independent verification tests for `observation_profile` against `wiki/spec/terminal-psi/observations.md`.

use super::*;
use crate::CodecError;
use semantic_vocabulary::*;
use terminal_psi::*;

fn value_decl(id: u64, value_type: ScalarType) -> ValueDeclaration {
    ValueDeclaration {
        id: ValueId::new(id).unwrap(),
        scalar_type: value_type,
        qualifications: ScalarQualificationSetId::ZERO,
    }
}

fn fixed_int(sign: IntegerSign, width: u16) -> ScalarType {
    ScalarType::Integer(IntegerType::new(sign, width).unwrap())
}

fn test_identity(seed: u8) -> TerminalPsiIdentity {
    TerminalPsiIdentity {
        vocabulary_marker: VocabularyMarker::CURRENT,
        program_fingerprint: SemanticFingerprint::from_bytes([seed; 32]),
    }
}

fn operation(id: u64, kind: OperationKind, result: OperationResult) -> Operation {
    Operation::unsuspended(OperationId::new(id).unwrap(), result, kind)
}

fn boundary_decl(
    id: u64,
    identity: TerminalIdentityIndex,
    completion: BoundaryCompletion,
    scalar: ScalarType,
) -> BoundaryMachineDeclaration {
    BoundaryMachineDeclaration {
        id: BoundaryMachineId::new(id).unwrap(),
        identity,
        owner: NominalDeclarationIdentity::new(identity),
        role: BoundaryDeclarationRole::Callable,
        kind: BoundaryRequirementKind::Machine,
        completion,
        declaration: None,
        numeric_intrinsic: None,
        attachment: None,
        unconditional_termination: false,
        parameter_order: vec![BoundaryParameterKind::Scalar],
        scalar_parameters: vec![scalar],
        result: BoundaryMachineResult::Unit,
        result_lifetimes: None,
        owning_service: None,
        service_reach_is_installation_bound: false,
        structural_parameters: vec![],
        crash_routes: vec![],
        result_reference_regions: vec![],
        requires: vec![],
        normal_qualifications: vec![],
        scalar_domain_requirements: vec![],
        membership_requires: vec![],
        membership_ensures: vec![],
        scalar_requires: vec![],
        scalar_ensures: vec![],
        reference_outputs: vec![],
        program_local_root_introductions: vec![],
        content_guarantees: vec![],
        fixed_service_reach: vec![],
        published_service_ceiling: vec![],
        published_synchronous_entries: vec![],
    }
}

fn single_block_module(
    operations: Vec<Operation>,
    terminator: Terminator,
    inputs: Vec<ValueDeclaration>,
) -> TerminalModule {
    let id = MachineId::new(1).unwrap();
    let entry = BlockId::new(1).unwrap();
    let mut block = Block::plain(entry, vec![], terminator);
    block.operations = operations.into();
    let parameter_order = vec![BoundaryParameterKind::Scalar; inputs.len()];
    let mut module = TerminalModule::for_entry(id);
    module.machines.push(TerminalMachine {
        id,
        entry,
        blocks: vec![block].into(),
        contract: MachineContract {
            parameters: inputs,
            parameter_order,
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        attachment: None,
        ranked_scc: None,
        call_formations: vec![].into(),
        structural_places: vec![].into(),
        block_entry_claims: vec![].into(),
        loan_completions: vec![].into(),
        content_identity_reshuffles: vec![].into(),
        content_partition_compositions: vec![].into(),
    });
    module
}

fn rich_module() -> TerminalModule {
    let mut identities = TerminalIdentityTableBuilder::default();
    let mut call = boundary_decl(
        2,
        identities.intern("host::log"),
        BoundaryCompletion::NormalReturn,
        ScalarType::Boolean,
    );
    call.crash_routes.push(CrashRouteBucket {
        cause: CrashCause::Abort,
        alternatives: vec![CrashRouteGuard::Truth],
    });
    let status = value_decl(1, fixed_int(IntegerSign::Signed, 32));
    let flag = value_decl(2, ScalarType::Boolean);
    let source_i64 = value_decl(3, fixed_int(IntegerSign::Signed, 64));
    let raw_f32 = value_decl(4, ScalarType::IeeeFloat(IeeeFloatFormat::Binary32));
    let exit = boundary_decl(
        3,
        identities.intern("core::ProcessExit::exit_process"),
        BoundaryCompletion::External(ExternalCompletionKind::ProcessExit),
        status.scalar_type,
    );
    let port = ServiceDeclaration {
        id: ServiceId::new(4).unwrap(),
        identity: identities.intern("hardware::port_io"),
        parents: vec![],
    };

    let entry_id = MachineId::new(1).unwrap();
    let block1 = BlockId::new(1).unwrap();
    let block2 = BlockId::new(2).unwrap();
    let mut entry_block = Block::plain(
        block1,
        vec![],
        Terminator::Conditional {
            condition: flag.id,
            when_true: SuccessorEdge {
                edge: EdgeId::new(10).unwrap(),
                target: block2,
                arguments: vec![],
                erased_arguments: vec![],
                erased_proof_arguments: vec![],
                structural_arguments: vec![],
                cleanup_actions: vec![],
            },
            when_false: SuccessorEdge {
                edge: EdgeId::new(11).unwrap(),
                target: block2,
                arguments: vec![],
                erased_arguments: vec![],
                erased_proof_arguments: vec![],
                structural_arguments: vec![],
                cleanup_actions: vec![],
            },
        },
    );
    entry_block.operations = vec![
        operation(
            11,
            OperationKind::BoundaryCall {
                boundary: call.id,
                arguments: vec![flag.id],
                structural_arguments: vec![],
                completion_receipts: vec![],
                requirement_obligations: vec![],
            },
            OperationResult::Unit,
        ),
        operation(
            12,
            OperationKind::PortWrite {
                service: port.id,
                port: 64,
                value: 32,
            },
            OperationResult::Unit,
        ),
        operation(
            13,
            OperationKind::TrappingInteger {
                operation: TrappingIntegerOperation::Convert {
                    operand: source_i64.id,
                },
            },
            OperationResult::Scalar(value_decl(5, fixed_int(IntegerSign::Unsigned, 8))),
        ),
        operation(
            14,
            OperationKind::FloatResultPolicy {
                policy: FloatResultPolicy::Trapping {
                    raw_result: raw_f32.id,
                },
            },
            OperationResult::Scalar(value_decl(6, raw_f32.scalar_type)),
        ),
        operation(
            15,
            OperationKind::FloatResultPolicy {
                policy: FloatResultPolicy::Saturating {
                    raw_result: raw_f32.id,
                    eligible: flag.id,
                },
            },
            OperationResult::Scalar(value_decl(7, raw_f32.scalar_type)),
        ),
    ]
    .into();
    let crash_block = Block::plain(
        block2,
        vec![],
        Terminator::Crash {
            edge: EdgeId::new(18).unwrap(),
            cause: CrashCause::Trap,
            site_guard: vec![],
            frontier_lower_bound: vec![],
        },
    );

    let exit_machine_id = MachineId::new(2).unwrap();
    let exit_block = Block::plain(
        BlockId::new(1).unwrap(),
        vec![],
        Terminator::ExternalCompletion {
            edge: EdgeId::new(19).unwrap(),
            boundary: exit.id,
            kind: ExternalCompletionKind::ProcessExit,
            arguments: vec![status.id],
            structural_arguments: vec![],
            requirement_obligations: vec![],
            frontier_lower_bound: vec![],
        },
    );

    let mut module = TerminalModule::for_entry(entry_id);
    module.identities = identities.build();
    module.interfaces.services.push(port);
    module.interfaces.boundary_machines.extend([call, exit]);
    module.machines.push(TerminalMachine {
        id: entry_id,
        entry: block1,
        blocks: vec![entry_block, crash_block].into(),
        contract: MachineContract {
            parameters: vec![status, flag, source_i64, raw_f32],
            parameter_order: vec![BoundaryParameterKind::Scalar; 4],
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        attachment: None,
        ranked_scc: None,
        call_formations: vec![].into(),
        structural_places: vec![].into(),
        block_entry_claims: vec![].into(),
        loan_completions: vec![].into(),
        content_identity_reshuffles: vec![].into(),
        content_partition_compositions: vec![].into(),
    });
    module.machines.push(TerminalMachine {
        id: exit_machine_id,
        entry: BlockId::new(1).unwrap(),
        blocks: vec![exit_block].into(),
        contract: MachineContract {
            parameters: vec![status],
            parameter_order: vec![BoundaryParameterKind::Scalar],
            ..MachineContract::empty(ContractId::new(2).unwrap())
        },
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        attachment: None,
        ranked_scc: None,
        call_formations: vec![].into(),
        structural_places: vec![].into(),
        block_entry_claims: vec![].into(),
        loan_completions: vec![].into(),
        content_identity_reshuffles: vec![].into(),
        content_partition_compositions: vec![].into(),
    });
    module
}

#[test]
fn rich_profile_round_trips_all_seven_groups_and_verifies_byte_for_byte() {
    let module = rich_module();
    let identity = test_identity(0x5a);
    let profile = derive_observation_profile_for_validated_module(&module, identity).unwrap();
    assert_eq!(profile.identity, identity);
    assert_eq!(profile.root.entry, MachineId::new(1).unwrap());
    assert_eq!(profile.root.inputs.len(), 4);
    assert_eq!(profile.root.result, ObservationResultSchema::Unit);
    assert_eq!(profile.crash_sites.len(), 1);
    assert_eq!(profile.boundary_crash_sites.len(), 1);
    assert_eq!(profile.operation_crash_sites.len(), 2);
    assert_eq!(profile.external_event_sites.len(), 2);
    assert_eq!(profile.terminal_external_sites.len(), 1);

    let encoded = encode_observation_profile(&profile).unwrap();
    assert!(encoded.starts_with(OBSERVATION_PROFILE_DOMAIN));
    let decoded = decode_observation_profile(&encoded).unwrap();
    assert_eq!(decoded, profile);

    let verified = verify_observation_profile_for_validated_module(
        &module,
        identity,
        &encoded,
        Some(identity.program_fingerprint),
    )
    .unwrap();
    assert_eq!(verified, profile);
}

#[test]
fn trapping_conversions_and_non_finite_floats_keep_exact_wire_denotations() {
    let source = value_decl(1, fixed_int(IntegerSign::Signed, 64));
    let raw = value_decl(2, ScalarType::IeeeFloat(IeeeFloatFormat::Binary32));
    let eligible = value_decl(3, ScalarType::Boolean);
    let convert = operation(
        4,
        OperationKind::TrappingInteger {
            operation: TrappingIntegerOperation::Convert { operand: source.id },
        },
        OperationResult::Scalar(value_decl(4, fixed_int(IntegerSign::Unsigned, 8))),
    );
    let trapping = operation(
        7,
        OperationKind::FloatResultPolicy {
            policy: FloatResultPolicy::Trapping { raw_result: raw.id },
        },
        OperationResult::Scalar(value_decl(5, raw.scalar_type)),
    );
    let saturating = operation(
        8,
        OperationKind::FloatResultPolicy {
            policy: FloatResultPolicy::Saturating {
                raw_result: raw.id,
                eligible: eligible.id,
            },
        },
        OperationResult::Scalar(value_decl(6, raw.scalar_type)),
    );
    let module = single_block_module(
        vec![convert, trapping, saturating],
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: vec![],
        },
        vec![source, raw, eligible],
    );
    let profile =
        derive_observation_profile_for_validated_module(&module, test_identity(1)).unwrap();
    assert_eq!(
        profile.operation_crash_sites,
        vec![
            ObservationOperationCrashSite {
                site: ObservationOperationSite {
                    machine: MachineId::new(1).unwrap(),
                    block: BlockId::new(1).unwrap(),
                    operation: OperationId::new(4).unwrap(),
                },
                cause: CrashCause::Trap,
                denotation: ObservationTrapDenotation::Integer {
                    primitive: TrappingIntegerPrimitive::Convert,
                    result: IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                    operand: IntegerType::new(IntegerSign::Signed, 64).unwrap(),
                },
            },
            ObservationOperationCrashSite {
                site: ObservationOperationSite {
                    machine: MachineId::new(1).unwrap(),
                    block: BlockId::new(1).unwrap(),
                    operation: OperationId::new(7).unwrap(),
                },
                cause: CrashCause::Trap,
                denotation: ObservationTrapDenotation::NonFiniteFloat(IeeeFloatFormat::Binary32),
            },
        ]
    );
    let bytes = encode_observation_profile(&profile).unwrap();
    assert_eq!(decode_observation_profile(&bytes).unwrap(), profile);
}

#[test]
fn decoder_rejects_header_schema_ordering_tag_and_trailing_violations() {
    let module = rich_module();
    let identity = test_identity(0x11);
    let profile = derive_observation_profile_for_validated_module(&module, identity).unwrap();
    let valid = encode_observation_profile(&profile).unwrap();

    // Empty profile rejects.
    assert_eq!(
        decode_observation_profile(&[]),
        Err(ObservationProfileError::EmptyProfile)
    );

    // Revision-1 domain tag rejects immediately at the domain tag.
    let mut v1 = valid.clone();
    v1[OBSERVATION_PROFILE_DOMAIN.len() - 1] = b'1';
    assert_eq!(
        decode_observation_profile(&v1),
        Err(ObservationProfileError::InvalidDomainTag)
    );

    // Unsupported schema version rejects.
    let mut bad_version = valid.clone();
    bad_version[OBSERVATION_PROFILE_DOMAIN.len()..OBSERVATION_PROFILE_DOMAIN.len() + 2]
        .copy_from_slice(&3u16.to_le_bytes());
    assert_eq!(
        decode_observation_profile(&bad_version),
        Err(ObservationProfileError::UnsupportedSchemaVersion(3))
    );

    // Unknown vocabulary marker rejects.
    let mut bad_vocab = valid.clone();
    let vocab_offset = OBSERVATION_PROFILE_DOMAIN.len() + 2;
    bad_vocab[vocab_offset..vocab_offset + 2].copy_from_slice(&142u16.to_le_bytes());
    assert_eq!(
        decode_observation_profile(&bad_vocab),
        Err(ObservationProfileError::UnsupportedVocabularyMarker(142))
    );

    // Zero module commitment rejects.
    let mut zero_commit = valid.clone();
    let commit_offset = OBSERVATION_PROFILE_DOMAIN.len() + 4;
    zero_commit[commit_offset..commit_offset + 32].fill(0);
    assert_eq!(
        decode_observation_profile(&zero_commit),
        Err(ObservationProfileError::ZeroModuleCommitment)
    );

    // Root row count 0 or 2 rejects.
    let root_count_offset = commit_offset + 32;
    for count in [0u32, 2u32] {
        let mut bad_root_count = valid.clone();
        bad_root_count[root_count_offset..root_count_offset + 4]
            .copy_from_slice(&count.to_le_bytes());
        assert_eq!(
            decode_observation_profile(&bad_root_count),
            Err(ObservationProfileError::InvalidRootCount(count))
        );
    }

    // Wrong row tag on root rejects.
    let mut wrong_root_tag = valid.clone();
    wrong_root_tag[root_count_offset + 4] = 2;
    assert_eq!(
        decode_observation_profile(&wrong_root_tag),
        Err(ObservationProfileError::UnexpectedRowTag {
            group: "entry",
            expected: 1,
            actual: 2,
        })
    );

    // Unknown row tag on root rejects.
    let mut unknown_root_tag = valid.clone();
    unknown_root_tag[root_count_offset + 4] = 99;
    assert_eq!(
        decode_observation_profile(&unknown_root_tag),
        Err(ObservationProfileError::InvalidTag(
            "ObservationRowGroup",
            99
        ))
    );

    // Trailing byte rejects.
    let mut trailing = valid.clone();
    trailing.push(0);
    assert_eq!(
        decode_observation_profile(&trailing),
        Err(ObservationProfileError::TrailingBytes(1))
    );

    // Unreasonably huge group count rejects without allocating.
    let mut huge_count = valid[..root_count_offset + 5].to_vec();
    huge_count.extend_from_slice(&1u64.to_le_bytes()); // entry machine id
    huge_count.extend_from_slice(&0u32.to_le_bytes()); // 0 inputs
    huge_count.push(1); // Unit result
    huge_count.extend_from_slice(&u32::MAX.to_le_bytes()); // malicious crash count
    assert_eq!(
        decode_observation_profile(&huge_count),
        Err(ObservationProfileError::Codec(CodecError::UnexpectedEnd))
    );
}

#[test]
fn encoder_and_decoder_reject_abort_in_trapping_ops_bad_schemas_and_bad_order() {
    let module = rich_module();
    let identity = test_identity(0x22);
    let base = derive_observation_profile_for_validated_module(&module, identity).unwrap();

    // Group 5 requires Trap cause, never Abort.
    let mut abort_trap = base.clone();
    abort_trap.operation_crash_sites[0].cause = CrashCause::Abort;
    assert_eq!(
        encode_observation_profile(&abort_trap),
        Err(ObservationProfileError::UnsupportedCauseInTrappingOperation(CrashCause::Abort))
    );

    // Address-width integer in root schema rejects.
    let mut address_input = base.clone();
    address_input.root.inputs[0] = ObservationInputSchema::Scalar(ObservationScalarSchema {
        comparison: ObservationComparisonRule::Exact,
        scalar_type: ScalarType::Integer(IntegerType::address(64).unwrap()),
    });
    assert!(matches!(
        encode_observation_profile(&address_input),
        Err(ObservationProfileError::InvalidScalarSchema(_))
    ));

    // Callable scalar in root result rejects.
    let mut callable_result = base.clone();
    callable_result.root.result = ObservationResultSchema::Scalar(ObservationScalarSchema {
        comparison: ObservationComparisonRule::Exact,
        scalar_type: ScalarType::Callable(CallableContractId::new(1).unwrap()),
    });
    assert!(matches!(
        encode_observation_profile(&callable_result),
        Err(ObservationProfileError::InvalidScalarSchema(_))
    ));

    // Duplicate structural qualifications reject.
    let dom = StructuralDomainId::new(3).unwrap();
    let mut dup_qual = base.clone();
    dup_qual.root.result = ObservationResultSchema::Structural(ObservationStructuralSchema {
        comparison: ObservationComparisonRule::Exact,
        structural_type: StructuralTypeId::new(5).unwrap(),
        multiplicity: StructuralMultiplicity::Linear,
        access: StructuralAccess::Owned,
        qualifications: vec![dom, dom],
    });
    assert!(matches!(
        encode_observation_profile(&dup_qual),
        Err(ObservationProfileError::InvalidStructuralSchema(_))
    ));

    // Duplicate crash site rejects.
    let mut dup_crash = base.clone();
    dup_crash.crash_sites.push(dup_crash.crash_sites[0]);
    assert_eq!(
        encode_observation_profile(&dup_crash),
        Err(ObservationProfileError::DuplicateSite("crash edges"))
    );

    // Unsorted trapping operations reject.
    let mut unsorted_traps = base.clone();
    unsorted_traps.operation_crash_sites.reverse();
    assert_eq!(
        encode_observation_profile(&unsorted_traps),
        Err(ObservationProfileError::NonCanonicalOrder(
            "trapping operation sites"
        ))
    );

    // Mutated PortWrite signature rejects.
    let mut bad_port = base.clone();
    bad_port.external_event_sites[1].result =
        ObservationResultSchema::Scalar(ObservationScalarSchema {
            comparison: ObservationComparisonRule::Exact,
            scalar_type: ScalarType::Boolean,
        });
    assert_eq!(
        encode_observation_profile(&bad_port),
        Err(ObservationProfileError::InvalidPortWriteSchema)
    );

    // Mutated ProcessExit signature rejects.
    let mut bad_exit = base.clone();
    bad_exit.terminal_external_sites[0].arguments =
        vec![ObservationInputSchema::Scalar(ObservationScalarSchema {
            comparison: ObservationComparisonRule::Exact,
            scalar_type: fixed_int(IntegerSign::Unsigned, 32),
        })];
    assert_eq!(
        encode_observation_profile(&bad_exit),
        Err(ObservationProfileError::InvalidExternalCompletionSchema)
    );

    // Non-canonical crash route bucket (empty alternatives) rejects.
    let mut empty_route = base.clone();
    empty_route.boundary_crash_sites[0]
        .route
        .alternatives
        .clear();
    assert_eq!(
        encode_observation_profile(&empty_route),
        Err(ObservationProfileError::NonCanonicalCrashRoute)
    );
}

#[test]
fn independent_verifier_rejects_every_changed_association() {
    let module = rich_module();
    let identity = test_identity(0x33);
    let base = derive_observation_profile_for_validated_module(&module, identity).unwrap();

    let verify = |mutated: &ObservationProfile, expected_commit: Option<SemanticFingerprint>| {
        let bytes = encode_observation_profile(mutated).unwrap();
        verify_observation_profile_for_validated_module(&module, identity, &bytes, expected_commit)
    };

    // 1. Mutated crash cause (Trap -> Abort).
    let mut mutated_crash = base.clone();
    mutated_crash.crash_sites[0].cause = CrashCause::Abort;
    assert_eq!(
        verify(&mutated_crash, None),
        Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::CrashSites
        ))
    );

    // 2. Swapped/renamed boundary identity.
    let mut renamed_boundary = base.clone();
    renamed_boundary.boundary_crash_sites[0].identity = "host::other".into();
    assert_eq!(
        verify(&renamed_boundary, None),
        Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::BoundaryCrashSites
        ))
    );

    // 3. Altered root argument/result schema.
    let mut altered_root = base.clone();
    altered_root.root.result = ObservationResultSchema::Scalar(ObservationScalarSchema {
        comparison: ObservationComparisonRule::Exact,
        scalar_type: ScalarType::Boolean,
    });
    assert_eq!(
        verify(&altered_root, None),
        Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::RootRow
        ))
    );

    // 4. Changed module commitment (both without and with expected commitment pin).
    let mut wrong_commitment = base.clone();
    wrong_commitment.identity = test_identity(0x44);
    assert_eq!(
        verify(&wrong_commitment, None),
        Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::ModuleCommitment
        ))
    );
    assert_eq!(
        verify(&wrong_commitment, Some(identity.program_fingerprint)),
        Err(ObservationProfileError::ExpectedCommitmentMismatch {
            expected: identity.program_fingerprint,
            actual: wrong_commitment.identity.program_fingerprint,
        })
    );

    // 5. Shifted operation coordinate in trapping operations.
    let mut shifted_trap = base.clone();
    shifted_trap.operation_crash_sites[1].site.operation = OperationId::new(99).unwrap();
    assert_eq!(
        verify(&shifted_trap, None),
        Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::OperationCrashSites
        ))
    );

    // 6. Altered ordinary external event identity.
    let mut altered_event = base.clone();
    altered_event.external_event_sites[0].kind = ObservationExternalEventKind::BoundaryCall {
        boundary: BoundaryMachineId::new(2).unwrap(),
        identity: "host::forged".into(),
    };
    assert_eq!(
        verify(&altered_event, None),
        Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::ExternalEventSites
        ))
    );

    // 7. Dropped terminal-external site.
    let mut dropped_exit = base.clone();
    dropped_exit.terminal_external_sites.clear();
    assert_eq!(
        verify(&dropped_exit, None),
        Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::TerminalExternalSites
        ))
    );
}

#[test]
fn unsupported_operations_and_invalid_shifts_refuse_profile_derivation() {
    let left = value_decl(1, fixed_int(IntegerSign::Unsigned, 16));
    let count = value_decl(2, fixed_int(IntegerSign::Unsigned, 8));
    let bad_shift = operation(
        1,
        OperationKind::TrappingInteger {
            operation: TrappingIntegerOperation::ShiftLeft {
                value: left.id,
                count: count.id,
            },
        },
        OperationResult::Scalar(value_decl(3, fixed_int(IntegerSign::Unsigned, 32))),
    );
    let module = single_block_module(
        vec![bad_shift],
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: vec![],
        },
        vec![left, count],
    );
    let error =
        derive_observation_profile_for_validated_module(&module, test_identity(7)).unwrap_err();
    assert!(
        matches!(error, ObservationProfileError::MalformedModule(ref msg) if msg.contains("invalid trapping integer")),
        "{error:?}"
    );

    // Unsupported hardware/atomic operation must fail explicitly rather than default to internal.
    let fence = operation(
        2,
        OperationKind::AtomicFence {
            ordering: language_core::atomic::FenceOrdering::ReceivePublish,
        },
        OperationResult::Unit,
    );
    let atomic_module = single_block_module(
        vec![fence],
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: vec![],
        },
        vec![],
    );
    assert_eq!(
        derive_observation_profile_for_validated_module(&atomic_module, test_identity(8)),
        Err(ObservationProfileError::UnsupportedOperation {
            kind: "AtomicFence",
            machine: MachineId::new(1).unwrap(),
            block: BlockId::new(1).unwrap(),
            operation: OperationId::new(2).unwrap(),
        })
    );
}

#[test]
fn wire_decoder_rejects_raw_byte_tampering_in_every_row_group() {
    use psi_declaration_encoding::wire::Writer;

    let write_header = |out: &mut Writer| {
        out.bytes(OBSERVATION_PROFILE_DOMAIN);
        out.u16(OBSERVATION_PROFILE_SCHEMA_VERSION);
        out.u16(VocabularyMarker::CURRENT.get());
        out.bytes(&[0x77; 32]);
    };
    let write_unit_root = |out: &mut Writer| {
        out.u32(1);
        out.u8(1); // Entry
        out.u64(1); // entry machine
        out.u32(0); // 0 inputs
        out.u8(1); // Unit result
    };

    // 1. Group 5 with Abort cause (tag 2) on the wire rejects.
    let mut abort_in_group5 = Writer::default();
    write_header(&mut abort_in_group5);
    write_unit_root(&mut abort_in_group5);
    abort_in_group5.u32(0); // crash edges
    abort_in_group5.u32(0); // boundary crashes
    abort_in_group5.u32(1); // 1 trapping operation
    abort_in_group5.u8(5); // TrappingOperation tag
    abort_in_group5.u64(1);
    abort_in_group5.u64(1);
    abort_in_group5.u64(4);
    abort_in_group5.u8(2); // Abort (forbidden in group 5)
    abort_in_group5.u8(9); // NonFiniteFloat
    abort_in_group5.u8(1); // Binary32
    abort_in_group5.u32(0); // events
    abort_in_group5.u32(0); // exits
    assert_eq!(
        decode_observation_profile(&abort_in_group5.finish()),
        Err(ObservationProfileError::UnsupportedCauseInTrappingOperation(CrashCause::Abort))
    );

    // 2. Group 5 with unknown denotation tag (10) on the wire rejects before reading carriers.
    let mut unknown_denotation = Writer::default();
    write_header(&mut unknown_denotation);
    write_unit_root(&mut unknown_denotation);
    unknown_denotation.u32(0);
    unknown_denotation.u32(0);
    unknown_denotation.u32(1);
    unknown_denotation.u8(5);
    unknown_denotation.u64(1);
    unknown_denotation.u64(1);
    unknown_denotation.u64(4);
    unknown_denotation.u8(1); // Trap
    unknown_denotation.u8(10); // unknown denotation tag
    unknown_denotation.u8(1);
    unknown_denotation.u32(0);
    unknown_denotation.u32(0);
    assert_eq!(
        decode_observation_profile(&unknown_denotation.finish()),
        Err(ObservationProfileError::InvalidTag(
            "ObservationTrapDenotation",
            10
        ))
    );

    // 3. Structural schema with nonzero projected qualification count rejects on the wire.
    let mut nonzero_projected = Writer::default();
    write_header(&mut nonzero_projected);
    nonzero_projected.u32(1);
    nonzero_projected.u8(1);
    nonzero_projected.u64(1);
    nonzero_projected.u32(0);
    nonzero_projected.u8(3); // Structural result
    nonzero_projected.u8(1); // Exact
    nonzero_projected.u64(9); // StructuralTypeId
    nonzero_projected.u8(3); // Linear
    nonzero_projected.u8(1); // Owned
    nonzero_projected.u32(0); // root qualifications
    nonzero_projected.u32(1); // non-zero projected count
    nonzero_projected.bytes(&[0; 20]);
    assert_eq!(
        decode_observation_profile(&nonzero_projected.finish()),
        Err(ObservationProfileError::NonZeroProjectedQualifications(1))
    );

    // 4. Out-of-order crash edges on the wire reject.
    let mut out_of_order_crashes = Writer::default();
    write_header(&mut out_of_order_crashes);
    write_unit_root(&mut out_of_order_crashes);
    out_of_order_crashes.u32(2);
    for edge in [9u64, 3u64] {
        out_of_order_crashes.u8(2);
        out_of_order_crashes.u64(1);
        out_of_order_crashes.u64(1);
        out_of_order_crashes.u64(edge);
        out_of_order_crashes.u8(1);
    }
    out_of_order_crashes.bytes(&[0; 16]);
    assert_eq!(
        decode_observation_profile(&out_of_order_crashes.finish()),
        Err(ObservationProfileError::NonCanonicalOrder("crash edges"))
    );

    // 5. Duplicate crash edges on the wire reject.
    let mut duplicate_crashes = Writer::default();
    write_header(&mut duplicate_crashes);
    write_unit_root(&mut duplicate_crashes);
    duplicate_crashes.u32(2);
    for cause in [1u8, 2u8] {
        duplicate_crashes.u8(2);
        duplicate_crashes.u64(1);
        duplicate_crashes.u64(1);
        duplicate_crashes.u64(5);
        duplicate_crashes.u8(cause);
    }
    duplicate_crashes.bytes(&[0; 16]);
    assert_eq!(
        decode_observation_profile(&duplicate_crashes.finish()),
        Err(ObservationProfileError::DuplicateSite("crash edges"))
    );

    // 6. Empty public identity string on an ordinary event rejects on the wire.
    let mut empty_identity = Writer::default();
    write_header(&mut empty_identity);
    write_unit_root(&mut empty_identity);
    empty_identity.u32(0); // crash edges
    empty_identity.u32(0); // boundary crashes
    empty_identity.u32(0); // trapping ops
    empty_identity.u32(1); // 1 ordinary event
    empty_identity.u8(3); // OrdinaryEvent
    empty_identity.u64(1);
    empty_identity.u64(1);
    empty_identity.u64(10);
    empty_identity.u8(1); // BoundaryCall
    empty_identity.u64(2); // boundary id
    empty_identity.u32(0); // empty identity text
    empty_identity.u32(0); // 0 args
    empty_identity.u8(1); // Unit result
    empty_identity.u32(0); // exits
    assert_eq!(
        decode_observation_profile(&empty_identity.finish()),
        Err(ObservationProfileError::EmptyPublicIdentity("boundary"))
    );

    // 7. Standalone derive_observation_profile + verify_observation_profile round-trip
    // through full encode_module / decode_module validation.
    let entry_id = MachineId::new(1).unwrap();
    let block_id = BlockId::new(1).unwrap();
    let module = single_block_module(
        vec![],
        Terminator::Crash {
            edge: EdgeId::new(1).unwrap(),
            cause: CrashCause::Trap,
            site_guard: vec![],
            frontier_lower_bound: vec![],
        },
        vec![],
    );
    let derived = derive_observation_profile(&module).unwrap();
    assert_eq!(derived.root.entry, entry_id);
    assert_eq!(
        derived.crash_sites,
        vec![ObservationCrashSite {
            site: ObservationEdgeSite {
                machine: entry_id,
                block: block_id,
                edge: EdgeId::new(1).unwrap(),
            },
            cause: CrashCause::Trap,
        }]
    );
    let bytes = encode_observation_profile(&derived).unwrap();
    let verified =
        verify_observation_profile(&module, &bytes, Some(derived.identity.program_fingerprint))
            .unwrap();
    assert_eq!(verified, derived);
}
