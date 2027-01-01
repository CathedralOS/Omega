// Round-trip, wire-tampering, and independent verification tests for `observation_profile` against `wiki/spec/terminal-psi/observations.md`.

use super::*;
use crate::CodecError;
use crate::semantic_module::entry_tests::{plain_boundary_machine, plain_value, unit_machine};
use semantic_vocabulary::*;
use terminal_psi::*;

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
        completion,
        parameter_order: vec![BoundaryParameterKind::Scalar],
        scalar_parameters: vec![scalar],
        scalar_secret_parameters: Vec::new(),
        ..plain_boundary_machine(id, identity.0)
    }
}

fn machine_with_blocks(
    id: u64,
    contract_id: u64,
    blocks: Vec<Block>,
    inputs: Vec<ValueDeclaration>,
) -> TerminalMachine {
    let mut machine = unit_machine(MachineId::new(id).unwrap());
    machine.declaration = None;
    machine.contract.id = ContractId::new(contract_id).unwrap();
    machine.contract.parameter_order = vec![BoundaryParameterKind::Scalar; inputs.len()];
    machine.contract.parameters = inputs;
    machine.entry = blocks[0].id;
    machine.blocks = blocks.into();
    machine
}

fn single_block_module(
    operations: Vec<Operation>,
    terminator: Terminator,
    inputs: Vec<ValueDeclaration>,
) -> TerminalModule {
    let mut block = Block::plain(BlockId::new(1).unwrap(), vec![], terminator);
    block.operations = operations.into();
    let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
    module
        .machines
        .push(machine_with_blocks(1, 1, vec![block], inputs));
    module
}

fn plain_successor(edge: u64, target: BlockId) -> SuccessorEdge {
    SuccessorEdge {
        edge: EdgeId::new(edge).unwrap(),
        target,
        arguments: vec![].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![].into(),
        cleanup_actions: vec![].into(),
    }
}

fn rich_module() -> TerminalModule {
    let mut identities = TerminalIdentityTableBuilder::default();
    let mut call = boundary_decl(
        2,
        identities.intern("host::log"),
        BoundaryCompletion::NormalReturn,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    call.crash_routes.push(CrashRouteBucket {
        cause: CrashCause::Abort,
        alternatives: vec![CrashRouteGuard::Truth],
    });
    let status = plain_value(1, fixed_int(IntegerSign::Signed, 32));
    let flag = plain_value(
        2,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let source_i64 = plain_value(3, fixed_int(IntegerSign::Signed, 64));
    let raw_f32 = plain_value(4, ScalarType::IeeeFloat(IeeeFloatFormat::Binary32));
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

    let block1 = BlockId::new(1).unwrap();
    let block2 = BlockId::new(2).unwrap();
    let mut entry_block = Block::plain(
        block1,
        vec![],
        Terminator::Conditional {
            condition: flag.id,
            when_true: plain_successor(10, block2).into(),
            when_false: plain_successor(11, block2).into(),
        },
    );
    entry_block.operations = vec![
        operation(
            11,
            OperationKind::BoundaryCall {
                boundary: call.id,
                arguments: vec![flag.id].into(),
                structural_arguments: vec![].into(),
                completion_receipts: vec![].into(),
                requirement_obligations: vec![].into(),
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
            OperationResult::Scalar(plain_value(5, fixed_int(IntegerSign::Unsigned, 8))),
        ),
        operation(
            14,
            OperationKind::FloatResultPolicy {
                policy: FloatResultPolicy::Trapping {
                    raw_result: raw_f32.id,
                },
            },
            OperationResult::Scalar(plain_value(6, raw_f32.scalar_type)),
        ),
        operation(
            15,
            OperationKind::FloatResultPolicy {
                policy: FloatResultPolicy::Saturating {
                    raw_result: raw_f32.id,
                    eligible: flag.id,
                },
            },
            OperationResult::Scalar(plain_value(7, raw_f32.scalar_type)),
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
    let exit_block = Block::plain(
        block1,
        vec![],
        Terminator::ExternalCompletion {
            edge: EdgeId::new(19).unwrap(),
            boundary: exit.id,
            kind: ExternalCompletionKind::ProcessExit,
            arguments: vec![status.id].into(),
            structural_arguments: vec![].into(),
            requirement_obligations: vec![].into(),
            frontier_lower_bound: vec![].into(),
        },
    );

    let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
    module.identities = identities.build();
    module.interfaces.services.push(port);
    module.interfaces.boundary_machines.extend([call, exit]);
    module.machines.push(machine_with_blocks(
        1,
        1,
        vec![entry_block, crash_block],
        vec![status, flag, source_i64, raw_f32],
    ));
    module
        .machines
        .push(machine_with_blocks(2, 2, vec![exit_block], vec![status]));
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
    assert_eq!(decode_observation_profile(&encoded).unwrap(), profile);
    assert_eq!(
        verify_observation_profile_for_validated_module(
            &module,
            identity,
            &encoded,
            Some(identity.program_fingerprint),
        )
        .unwrap(),
        profile
    );
}

#[test]
fn trapping_conversions_and_non_finite_floats_keep_exact_wire_denotations() {
    let source = plain_value(1, fixed_int(IntegerSign::Signed, 64));
    let raw = plain_value(2, ScalarType::IeeeFloat(IeeeFloatFormat::Binary32));
    let eligible = plain_value(
        3,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let module = single_block_module(
        vec![
            operation(
                4,
                OperationKind::TrappingInteger {
                    operation: TrappingIntegerOperation::Convert { operand: source.id },
                },
                OperationResult::Scalar(plain_value(4, fixed_int(IntegerSign::Unsigned, 8))),
            ),
            operation(
                7,
                OperationKind::FloatResultPolicy {
                    policy: FloatResultPolicy::Trapping { raw_result: raw.id },
                },
                OperationResult::Scalar(plain_value(5, raw.scalar_type)),
            ),
            operation(
                8,
                OperationKind::FloatResultPolicy {
                    policy: FloatResultPolicy::Saturating {
                        raw_result: raw.id,
                        eligible: eligible.id,
                    },
                },
                OperationResult::Scalar(plain_value(6, raw.scalar_type)),
            ),
        ],
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: vec![].into(),
        },
        vec![source, raw, eligible],
    );
    let profile =
        derive_observation_profile_for_validated_module(&module, test_identity(1)).unwrap();
    let op_site = |operation_id| ObservationOperationSite {
        machine: MachineId::new(1).unwrap(),
        block: BlockId::new(1).unwrap(),
        operation: OperationId::new(operation_id).unwrap(),
    };
    assert_eq!(
        profile.operation_crash_sites,
        vec![
            ObservationOperationCrashSite {
                site: op_site(4),
                cause: CrashCause::Trap,
                denotation: ObservationTrapDenotation::Integer {
                    primitive: TrappingIntegerPrimitive::Convert,
                    result: IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                    operand: IntegerType::new(IntegerSign::Signed, 64).unwrap(),
                },
            },
            ObservationOperationCrashSite {
                site: op_site(7),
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
    let profile =
        derive_observation_profile_for_validated_module(&rich_module(), test_identity(0x11))
            .unwrap();
    let valid = encode_observation_profile(&profile).unwrap();
    let domain_len = OBSERVATION_PROFILE_DOMAIN.len();
    let commit_offset = domain_len + 4;
    let root_count_offset = commit_offset + 32;

    assert_eq!(
        decode_observation_profile(&[]),
        Err(ObservationProfileError::EmptyProfile)
    );
    let assert_patched = |mutate: &dyn Fn(&mut Vec<u8>), expected: ObservationProfileError| {
        let mut candidate = valid.clone();
        mutate(&mut candidate);
        assert_eq!(decode_observation_profile(&candidate), Err(expected));
    };
    assert_patched(
        &|bytes| bytes[domain_len - 1] = b'1',
        ObservationProfileError::InvalidDomainTag,
    );
    assert_patched(
        &|bytes| bytes[domain_len..domain_len + 2].copy_from_slice(&3u16.to_le_bytes()),
        ObservationProfileError::UnsupportedSchemaVersion(3),
    );
    assert_patched(
        &|bytes| bytes[domain_len + 2..domain_len + 4].copy_from_slice(&142u16.to_le_bytes()),
        ObservationProfileError::UnsupportedVocabularyMarker(142),
    );
    assert_patched(
        &|bytes| bytes[commit_offset..commit_offset + 32].fill(0),
        ObservationProfileError::ZeroModuleCommitment,
    );
    for count in [0u32, 2u32] {
        assert_patched(
            &|bytes| {
                bytes[root_count_offset..root_count_offset + 4]
                    .copy_from_slice(&count.to_le_bytes());
            },
            ObservationProfileError::InvalidRootCount(count),
        );
    }
    assert_patched(
        &|bytes| bytes[root_count_offset + 4] = 2,
        ObservationProfileError::UnexpectedRowTag {
            group: "entry",
            expected: 1,
            actual: 2,
        },
    );
    assert_patched(
        &|bytes| bytes[root_count_offset + 4] = 99,
        ObservationProfileError::InvalidTag("ObservationRowGroup", 99),
    );
    assert_patched(
        &|bytes| bytes.push(0),
        ObservationProfileError::TrailingBytes(1),
    );

    // Unreasonably huge group count rejects without allocating.
    let mut huge_count = valid[..root_count_offset + 5].to_vec();
    huge_count.extend_from_slice(&1u64.to_le_bytes());
    huge_count.extend_from_slice(&0u32.to_le_bytes());
    huge_count.push(1);
    huge_count.extend_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(
        decode_observation_profile(&huge_count),
        Err(ObservationProfileError::Codec(CodecError::UnexpectedEnd))
    );
}

#[test]
fn encoder_and_decoder_reject_abort_in_trapping_ops_bad_schemas_and_bad_order() {
    let base = derive_observation_profile_for_validated_module(&rich_module(), test_identity(0x22))
        .unwrap();
    let exact_scalar = |scalar_type| ObservationScalarSchema {
        comparison: ObservationComparisonRule::Exact,
        scalar_type,
    };
    let assert_encode_err = |mutate: fn(&mut ObservationProfile), expected| {
        let mut candidate = base.clone();
        mutate(&mut candidate);
        assert_eq!(encode_observation_profile(&candidate), Err(expected));
    };

    assert_encode_err(
        |profile| profile.operation_crash_sites[0].cause = CrashCause::Abort,
        ObservationProfileError::UnsupportedCauseInTrappingOperation(CrashCause::Abort),
    );
    assert_encode_err(
        |profile| profile.crash_sites.push(profile.crash_sites[0]),
        ObservationProfileError::DuplicateSite("crash edges"),
    );
    assert_encode_err(
        |profile| profile.operation_crash_sites.reverse(),
        ObservationProfileError::NonCanonicalOrder("trapping operation sites"),
    );
    assert_encode_err(
        |profile| {
            profile.external_event_sites[1].result =
                ObservationResultSchema::Scalar(ObservationScalarSchema {
                    comparison: ObservationComparisonRule::Exact,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                });
        },
        ObservationProfileError::InvalidPortWriteSchema,
    );
    assert_encode_err(
        |profile| {
            profile.terminal_external_sites[0].arguments =
                vec![ObservationInputSchema::Scalar(ObservationScalarSchema {
                    comparison: ObservationComparisonRule::Exact,
                    scalar_type: fixed_int(IntegerSign::Unsigned, 32),
                })];
        },
        ObservationProfileError::InvalidExternalCompletionSchema,
    );
    assert_encode_err(
        |profile| profile.boundary_crash_sites[0].route.alternatives.clear(),
        ObservationProfileError::NonCanonicalCrashRoute,
    );

    // Address-width integer, callable scalar, and duplicate structural qualifications reject.
    let mut address_input = base.clone();
    address_input.root.inputs[0] = ObservationInputSchema::Scalar(exact_scalar(
        ScalarType::Integer(IntegerType::address(64).unwrap()),
    ));
    assert!(matches!(
        encode_observation_profile(&address_input),
        Err(ObservationProfileError::InvalidScalarSchema(_))
    ));
    let mut callable_result = base.clone();
    callable_result.root.result = ObservationResultSchema::Scalar(exact_scalar(
        ScalarType::Callable(CallableContractId::new(1).unwrap()),
    ));
    assert!(matches!(
        encode_observation_profile(&callable_result),
        Err(ObservationProfileError::InvalidScalarSchema(_))
    ));
    let dom = StructuralDomainId::new(3).unwrap();
    let mut dup_qual = base;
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

    type Mutation = fn(&mut ObservationProfile);
    let cases: [(Mutation, ObservationProfileMismatch); 6] = [
        (
            |profile| profile.crash_sites[0].cause = CrashCause::Abort,
            ObservationProfileMismatch::CrashSites,
        ),
        (
            |profile| profile.boundary_crash_sites[0].identity = "host::other".into(),
            ObservationProfileMismatch::BoundaryCrashSites,
        ),
        (
            |profile| {
                profile.root.result = ObservationResultSchema::Scalar(ObservationScalarSchema {
                    comparison: ObservationComparisonRule::Exact,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                });
            },
            ObservationProfileMismatch::RootRow,
        ),
        (
            |profile| {
                profile.operation_crash_sites[1].site.operation = OperationId::new(99).unwrap();
            },
            ObservationProfileMismatch::OperationCrashSites,
        ),
        (
            |profile| {
                profile.external_event_sites[0].kind = ObservationExternalEventKind::BoundaryCall {
                    boundary: BoundaryMachineId::new(2).unwrap(),
                    identity: "host::forged".into(),
                };
            },
            ObservationProfileMismatch::ExternalEventSites,
        ),
        (
            |profile| profile.terminal_external_sites.clear(),
            ObservationProfileMismatch::TerminalExternalSites,
        ),
    ];
    for (mutate, mismatch) in cases {
        let mut candidate = base.clone();
        mutate(&mut candidate);
        assert_eq!(
            verify(&candidate, None),
            Err(ObservationProfileError::ProfileMismatch(mismatch))
        );
    }

    // Changed module commitment (both without and with expected commitment pin).
    let mut wrong_commitment = base;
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
}

#[test]
fn unsupported_operations_and_invalid_shifts_refuse_profile_derivation() {
    let left = plain_value(1, fixed_int(IntegerSign::Unsigned, 16));
    let count = plain_value(2, fixed_int(IntegerSign::Unsigned, 8));
    let unit_return = || Terminator::ReturnUnit {
        edge: EdgeId::new(1).unwrap(),
        cleanup_actions: vec![].into(),
    };
    let module = single_block_module(
        vec![operation(
            1,
            OperationKind::TrappingInteger {
                operation: TrappingIntegerOperation::ShiftLeft {
                    value: left.id,
                    count: count.id,
                },
            },
            OperationResult::Scalar(plain_value(3, fixed_int(IntegerSign::Unsigned, 32))),
        )],
        unit_return(),
        vec![left, count],
    );
    let error =
        derive_observation_profile_for_validated_module(&module, test_identity(7)).unwrap_err();
    assert!(
        matches!(error, ObservationProfileError::MalformedModule(ref msg) if msg.contains("invalid trapping integer")),
        "{error:?}"
    );

    // Unsupported hardware/atomic operation must fail explicitly rather than default to internal.
    let atomic_module = single_block_module(
        vec![operation(
            2,
            OperationKind::AtomicFence {
                ordering: language_core::atomic::FenceOrdering::ReceivePublish,
            },
            OperationResult::Unit,
        )],
        unit_return(),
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

    let build_raw = |with_unit_root: bool, body: fn(&mut Writer)| {
        let mut out = Writer::default();
        out.bytes(OBSERVATION_PROFILE_DOMAIN);
        out.u16(OBSERVATION_PROFILE_SCHEMA_VERSION);
        out.u16(VocabularyMarker::CURRENT.get());
        out.bytes(&[0x77; 32]);
        if with_unit_root {
            out.u32(1);
            out.u8(1);
            out.u64(1);
            out.u32(0);
            out.u8(1);
        }
        body(&mut out);
        out.finish()
    };

    // 1..6: Abort in group 5, unknown denotation tag, nonzero projected count,
    // out-of-order crash edges, duplicate crash edges, empty event identity.
    let cases: [(bool, fn(&mut Writer), ObservationProfileError); 6] = [
        (
            true,
            |out| {
                out.u32(0);
                out.u32(0);
                out.u32(1);
                out.u8(5);
                out.u64(1);
                out.u64(1);
                out.u64(4);
                out.u8(2);
                out.u8(9);
                out.u8(1);
                out.u32(0);
                out.u32(0);
            },
            ObservationProfileError::UnsupportedCauseInTrappingOperation(CrashCause::Abort),
        ),
        (
            true,
            |out| {
                out.u32(0);
                out.u32(0);
                out.u32(1);
                out.u8(5);
                out.u64(1);
                out.u64(1);
                out.u64(4);
                out.u8(1);
                out.u8(10);
                out.u8(1);
                out.u32(0);
                out.u32(0);
            },
            ObservationProfileError::InvalidTag("ObservationTrapDenotation", 10),
        ),
        (
            false,
            |out| {
                out.u32(1);
                out.u8(1);
                out.u64(1);
                out.u32(0);
                out.u8(3);
                out.u8(1);
                out.u64(9);
                out.u8(3);
                out.u8(1);
                out.u32(0);
                out.u32(1);
                out.bytes(&[0; 20]);
            },
            ObservationProfileError::NonZeroProjectedQualifications(1),
        ),
        (
            true,
            |out| {
                out.u32(2);
                for edge in [9u64, 3u64] {
                    out.u8(2);
                    out.u64(1);
                    out.u64(1);
                    out.u64(edge);
                    out.u8(1);
                }
                out.bytes(&[0; 16]);
            },
            ObservationProfileError::NonCanonicalOrder("crash edges"),
        ),
        (
            true,
            |out| {
                out.u32(2);
                for cause in [1u8, 2u8] {
                    out.u8(2);
                    out.u64(1);
                    out.u64(1);
                    out.u64(5);
                    out.u8(cause);
                }
                out.bytes(&[0; 16]);
            },
            ObservationProfileError::DuplicateSite("crash edges"),
        ),
        (
            true,
            |out| {
                out.u32(0);
                out.u32(0);
                out.u32(0);
                out.u32(1);
                out.u8(3);
                out.u64(1);
                out.u64(1);
                out.u64(10);
                out.u8(1);
                out.u64(2);
                out.u32(0);
                out.u32(0);
                out.u8(1);
                out.u32(0);
            },
            ObservationProfileError::EmptyPublicIdentity("boundary"),
        ),
    ];
    for (with_unit_root, body, expected) in cases {
        assert_eq!(
            decode_observation_profile(&build_raw(with_unit_root, body)),
            Err(expected)
        );
    }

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
    assert_eq!(
        verify_observation_profile(&module, &bytes, Some(derived.identity.program_fingerprint))
            .unwrap(),
        derived
    );
}
