//! Pin site coordinates, declaration identities and failure carriers independently
//! of the profile writer. Scalar inputs below are declarations, not execution data.
use super::encode_sites;
use semantic_vocabulary::*;
use terminal_psi::*;

fn declaration(id: u64, ty: ScalarType) -> ValueDeclaration {
    ValueDeclaration {
        id: ValueId::new(id).unwrap(),
        scalar_type: ty,
        qualifications: ScalarQualificationSetId::ZERO,
    }
}

fn machine(
    operations: Vec<Operation>,
    terminator: Terminator,
    inputs: Vec<ValueDeclaration>,
) -> TerminalModule {
    let id = MachineId::new(1).unwrap();
    let entry = BlockId::new(1).unwrap();
    let mut block = Block::plain(entry, vec![], terminator);
    block.operations = operations;
    let mut module = TerminalModule::for_entry(id);
    module.machines.push(TerminalMachine {
        id,
        entry,
        blocks: vec![block],
        contract: MachineContract {
            parameters: inputs,
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
        assembly_target_requirement: RegisterTargetApplicability::Any,
        attachment: None,
        ranked_scc: None,
        call_formations: vec![],
        structural_places: vec![],
        block_entry_claims: vec![],
        loan_completions: vec![],
        content_identity_reshuffles: vec![],
        content_partition_compositions: vec![],
    });
    module
}

fn operation(id: u64, kind: OperationKind, result: OperationResult) -> Operation {
    Operation::unsuspended(OperationId::new(id).unwrap(), result, kind)
}

fn coordinate(bytes: &mut Vec<u8>, tag: u8, id: u64) {
    bytes.push(tag);
    for part in [1u64, 1, id] {
        bytes.extend_from_slice(&part.to_le_bytes());
    }
}

fn rows(module: &TerminalModule) -> Vec<u8> {
    let mut bytes = vec![];
    encode_sites(module, &mut |row| {
        bytes.extend_from_slice(row);
        Ok(())
    })
    .unwrap();
    bytes
}

#[test]
fn trapping_conversions_keep_both_carriers_and_only_trapping_float_policies_add_a_site() {
    let integer = |sign, width| ScalarType::Integer(IntegerType::new(sign, width).unwrap());
    let source = declaration(1, integer(IntegerSign::Signed, 64));
    let raw = declaration(2, ScalarType::IeeeFloat(IeeeFloatFormat::Binary32));
    let eligible = declaration(3, ScalarType::Boolean);
    let convert = operation(
        4,
        OperationKind::TrappingInteger {
            operation: TrappingIntegerOperation::Convert { operand: source.id },
        },
        OperationResult::Scalar(declaration(4, integer(IntegerSign::Unsigned, 8))),
    );
    let trapping = operation(
        7,
        OperationKind::FloatResultPolicy {
            policy: FloatResultPolicy::Trapping { raw_result: raw.id },
        },
        OperationResult::Scalar(declaration(5, raw.scalar_type)),
    );
    let saturating = operation(
        8,
        OperationKind::FloatResultPolicy {
            policy: FloatResultPolicy::Saturating {
                raw_result: raw.id,
                eligible: eligible.id,
            },
        },
        OperationResult::Scalar(declaration(6, raw.scalar_type)),
    );
    let module = machine(
        vec![convert, trapping, saturating],
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: vec![],
        },
        vec![source, raw, eligible],
    );
    let mut expected = vec![0; 8]; // edge crashes and boundary crashes
    expected.extend_from_slice(&2u32.to_le_bytes());
    coordinate(&mut expected, 5, 4);
    expected.extend_from_slice(&[1, 8, 2, 8, 0, 1, 64, 0]); // Trap, convert, u8 result, i64 source
    coordinate(&mut expected, 5, 7);
    expected.extend_from_slice(&[1, 9, 1]); // Trap, non-finite, binary32
    expected.extend_from_slice(&[0; 8]);
    assert_eq!(rows(&module), expected);
}

fn boundary(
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

fn identity(out: &mut Vec<u8>, id: u64, name: &str) {
    out.extend_from_slice(&id.to_le_bytes());
    out.extend_from_slice(&(name.len() as u32).to_le_bytes());
    out.extend_from_slice(name.as_bytes());
}

#[test]
fn boundary_routes_port_writes_and_terminal_transfers_have_distinct_rows() {
    let mut identities = TerminalIdentityTableBuilder::default();
    let mut call = boundary(
        2,
        identities.intern("log"),
        BoundaryCompletion::NormalReturn,
        ScalarType::Boolean,
    );
    call.crash_routes.push(CrashRouteBucket {
        cause: CrashCause::Abort,
        alternatives: vec![CrashRouteGuard::Truth],
    });
    let status = declaration(
        1,
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap()),
    );
    let flag = declaration(2, ScalarType::Boolean);
    let exit = boundary(
        3,
        identities.intern("exit"),
        BoundaryCompletion::External(ExternalCompletionKind::ProcessExit),
        status.scalar_type,
    );
    let port = ServiceDeclaration {
        id: ServiceId::new(4).unwrap(),
        identity: identities.intern("port"),
        parents: vec![],
    };
    let mut module = machine(
        vec![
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
        ],
        Terminator::ExternalCompletion {
            edge: EdgeId::new(19).unwrap(),
            boundary: exit.id,
            kind: ExternalCompletionKind::ProcessExit,
            arguments: vec![status.id],
            structural_arguments: vec![],
            requirement_obligations: vec![],
            frontier_lower_bound: vec![],
        },
        vec![status, flag],
    );
    module.identities = identities.build();
    module.interfaces.services.push(port);
    module.interfaces.boundary_machines.extend([call, exit]);

    let mut expected = vec![0; 4];
    expected.extend_from_slice(&1u32.to_le_bytes());
    coordinate(&mut expected, 4, 11);
    identity(&mut expected, 2, "log");
    expected.extend_from_slice(&[2, 1, 0, 0, 0, 0]); // Abort with a single Truth alternative
    expected.extend_from_slice(&0u32.to_le_bytes());
    expected.extend_from_slice(&2u32.to_le_bytes());
    coordinate(&mut expected, 3, 11);
    expected.push(1);
    identity(&mut expected, 2, "log");
    expected.extend_from_slice(&[1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1]); // Boolean in, Unit out
    coordinate(&mut expected, 3, 12);
    expected.push(2);
    identity(&mut expected, 4, "port");
    expected.extend_from_slice(&[2, 0, 0, 0, 1, 2, 2, 16, 0, 1, 2, 2, 8, 0, 0, 0, 0, 0, 1]); // u16 and u8 in, Unit out
    expected.extend_from_slice(&1u32.to_le_bytes());
    coordinate(&mut expected, 6, 19);
    identity(&mut expected, 3, "exit");
    expected.extend_from_slice(&[1, 1, 0, 0, 0, 1, 2, 1, 32, 0, 0, 0, 0, 0]); // ProcessExit with signed 32-bit status
    assert_eq!(rows(&module), expected);
}

#[test]
fn a_shift_with_the_wrong_left_carrier_cannot_publish_a_trap_row() {
    let integer =
        |width| ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, width).unwrap());
    let left = declaration(1, integer(16));
    let count = declaration(2, integer(8));
    let shift = operation(
        1,
        OperationKind::TrappingInteger {
            operation: TrappingIntegerOperation::ShiftLeft {
                value: left.id,
                count: count.id,
            },
        },
        OperationResult::Scalar(declaration(3, integer(32))),
    );
    let module = machine(
        vec![shift],
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: vec![],
        },
        vec![left, count],
    );
    let error = encode_sites(&module, &mut |_| Ok(())).unwrap_err();
    assert!(error.contains("invalid trapping integer"), "{error}");
}
