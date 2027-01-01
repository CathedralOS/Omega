// Integration tests inventorying the operation families of saved `.psi` fixtures, verifying
// producer-trust refusal on decoded bytes, and confirming ordinary loaders reject
// synchronization images and certificates; this inventory grants no execution authority.
#[path = "../../../../../tests/support/fixture_repository.rs"]
mod fixture_repository;
#[path = "../../../../../tests/support/provider_choice_programs.rs"]
mod programs;

use std::collections::{BTreeMap, BTreeSet};
use terminal_codec::{CanonicalTerminalArtifact, CanonicalTerminalArtifactError, CodecError};
use terminal_psi::{
    OperationKind, OperationResult, TargetMachineCallable, TerminalMachineResult, Terminator,
};
use terminal_semantics::callable_values::boundary_call_reach;
use terminal_semantics::static_reach::direct_machine_service_reach;

fn operation_family(name: &str, operation: &OperationKind) -> &'static str {
    match operation {
        OperationKind::BoundaryCall { .. } => "boundary call",
        OperationKind::Call { .. }
        | OperationKind::CallUnit { .. }
        | OperationKind::CallStructuralScalar { .. }
        | OperationKind::CallStructuralWithScalarArguments { .. } => "local call",
        OperationKind::IntegerConstant { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::ExactIntegerAdd { .. }
        | OperationKind::ExactIntegerMultiply { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::BooleanNot { .. } => "scalar",
        OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::EstablishRecord { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishStructuralCase { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::MoveStructuralValue { .. }
        | OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::StoreStructuralField { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::StructuralLeafCopy { .. }
        | OperationKind::StructuralScalarFieldStore { .. } => "storage",
        other => panic!("{name} has an unclassified operation {other:?}"),
    }
}

fn inventory(
    name: &str,
    artifact: &CanonicalTerminalArtifact,
    boundaries: usize,
    expected: &[&str],
) {
    // None of the decoded fixtures has in-process producer custody, even
    // when the independent Lean receiver can prove its unit-call graph.
    assert!(
        matches!(
            terminal_interpreter::TerminalProgram::borrow(artifact.view()),
            Err(psi_authorization::ArtifactTrustError::ProducerTrustRequired)
        ),
        "{name}"
    );
    assert!(
        matches!(
            terminal_interpreter::TerminalProgram::borrow_admitted(artifact.view()),
            Err(psi_authorization::ArtifactTrustError::ProducerTrustRequired)
        ),
        "{name}"
    );
    assert!(
        matches!(
            terminal_interpreter::TerminalProgram::retain(artifact.retain_code()),
            Err(psi_authorization::ArtifactTrustError::ProducerTrustRequired)
        ),
        "{name}"
    );
    let module = artifact.semantic_module();
    let Some(TargetMachineCallable::Machine(entry)) = module.entry else {
        panic!("{name} has no local entry");
    };
    // Unbound reach records demand even where a target could supply a provider.
    let reach = boundary_call_reach(module, entry, &[]).unwrap();
    assert_eq!(reach.boundaries.len(), boundaries, "{name}");
    let mut reached_kinds = BTreeMap::<&str, usize>::new();
    let mut returns = 0;
    let mut services = BTreeSet::new();
    let mut dormant = BTreeMap::<&str, usize>::new();
    // Scan every retained block. Machine reach overapproximates block reach.
    for machine in &module.machines {
        let reached = reach.reached_machines.contains(&machine.id);
        let kinds = if reached {
            services.extend(direct_machine_service_reach(module, machine).unwrap());
            &mut reached_kinds
        } else {
            &mut dormant
        };
        for block in &machine.blocks {
            for op in &block.operations {
                let kind = operation_family(name, &op.kind);
                *kinds.entry(kind).or_default() += 1;
            }
            match &block.terminator {
                Terminator::ReturnUnit {
                    cleanup_actions, ..
                } if cleanup_actions.is_empty() => returns += usize::from(reached),
                Terminator::Return { .. } | Terminator::ReturnStructural { .. } => {
                    *kinds.entry("value return").or_default() += 1
                }
                Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. } => {
                    *kinds.entry("control flow").or_default() += 1
                }
                other => panic!("{name} has an unclassified terminator {other:?}"),
            }
        }
    }
    println!(
        "{name} machines={} reachable={} boundary_demand={boundaries} direct_services={services:?} reached_unit_returns={returns} reached_kinds={reached_kinds:?} outside_reach={dormant:?}",
        module.machines.len(),
        reach.reached_machines.len()
    );
    assert!(
        services.is_empty(),
        "{name} now needs direct services {services:?}"
    );
    assert!(reach.reached_machines.contains(&entry), "{name}");
    assert_eq!(
        reached_kinds.keys().copied().collect::<Vec<_>>(),
        expected,
        "{name}"
    );
}

// Compare the production decoder with the unit-call graphs expected by
// the Lean receiver. Check even the uncalled provider body. An empty
// boundary-demand set alone would say nothing about its instructions.
fn check_unit_graph(name: &str, graph: &[&[u64]]) {
    let artifact = programs::open(fixture_repository::root(), name);
    let module = artifact.semantic_module();
    let Some(TargetMachineCallable::Machine(entry)) = module.entry else {
        panic!("{name} has no local entry");
    };
    assert_eq!(entry.get(), 1, "{name}");
    assert_eq!(module.machines.len(), graph.len(), "{name}");
    for (index, (machine, callees)) in module.machines.iter().zip(graph).enumerate() {
        assert_eq!(machine.id.get(), index as u64 + 1, "{name}");
        assert_eq!(machine.result, TerminalMachineResult::Unit, "{name}");
        assert!(machine.parameters.is_empty() && machine.structural_parameters.is_empty());
        assert!(
            machine.erased_scalar_formals.is_empty() && machine.erased_proof_formals.is_empty()
        );
        let [block] = machine.blocks.as_slice() else {
            panic!("{name} machine {:?} needs exactly one block", machine.id);
        };
        assert_eq!(machine.entry, block.id);
        assert_eq!(block.id.get(), 1);
        assert!(block.parameters.is_empty() && block.structural_parameters.is_empty());
        assert!(block.erased_scalar_formals.is_empty() && block.erased_proof_formals.is_empty());
        assert!(block.assembly_exit.is_none());
        let Terminator::ReturnUnit {
            cleanup_actions, ..
        } = &block.terminator
        else {
            panic!("{name} machine {:?} needs a unit return", machine.id);
        };
        assert!(cleanup_actions.is_empty(), "{name}");
        assert_eq!(block.operations.len(), callees.len(), "{name}");
        for (op, &target) in block.operations.iter().zip(*callees) {
            assert_eq!(op.result, OperationResult::Unit);
            assert!(op.suspension_crossing.is_none());
            assert!(op.static_reach_binding.is_none());
            assert_eq!(
                op.kind,
                OperationKind::CallUnit {
                    callee: semantic_vocabulary::MachineId::new(target).unwrap(),
                    arguments: vec![].into(),
                    erased_arguments: vec![].into(),
                    erased_proof_arguments: vec![].into(),
                    structural_arguments: vec![].into(),
                    claim_transfers: vec![].into(),
                    requirement_obligations: vec![].into(),
                    crash_continuations: vec![].into(),
                },
                "{name}"
            );
        }
    }
}

#[test]
fn saved_unit_calls_match_the_lean_fixture_graphs() {
    check_unit_graph(programs::UNREACHED_DEFAULT, &[&[], &[]]);
    // The source driver emits main, its local helper, then the unused provider.
    check_unit_graph(programs::UNREACHED_HELPER, &[&[2], &[], &[]]);
}

#[test]
fn saved_synchronization_coverage() {
    let root = fixture_repository::root();
    let calls = root.join("tests/fixtures/calls/run/scalar_contract_route_exit");
    let old = std::fs::read(calls.join("linux_x86_64.pre_namespace.psi")).unwrap();
    assert!(matches!(
        CanonicalTerminalArtifact::from_bytes(&old),
        Err(CanonicalTerminalArtifactError::Semantic(
            CodecError::UnsupportedFormatMarker(289)
        ))
    ));
    println!("linux_x86_64.pre_namespace.psi rejected at marker 289");
    let scalar = std::fs::read(calls.join("linux_x86_64.psi")).unwrap();
    inventory(
        "linux_x86_64.psi",
        &CanonicalTerminalArtifact::from_bytes(&scalar).unwrap(),
        0,
        &["control flow", "local call", "scalar", "value return"],
    );
    let inspect = |name, boundaries, kinds: &[&str]| {
        inventory(name, &programs::open(root, name), boundaries, kinds);
    };
    inspect(programs::UNREACHED_DEFAULT, 0, &[]);
    inspect(programs::UNREACHED_HELPER, 0, &["local call"]);
    for name in [
        programs::REACHED_DEFAULT,
        programs::OVERRIDE,
        programs::MISSING,
        programs::FOREIGN_DEFAULT,
    ] {
        inspect(name, 1, &["boundary call"]);
    }
}

// Reconstruct the self-host saved synchronization example in the companion
// proofs. Its PSITERM dialect has format 321 and vocabulary 144.
fn saved_sync_image() -> Vec<u8> {
    let mut bytes = b"PSITERM\0".to_vec();
    bytes.extend(321u16.to_le_bytes());
    bytes.extend(144u16.to_le_bytes());
    bytes.push(1);
    bytes.extend(1u64.to_le_bytes()); // entry
    bytes.extend([0; 16]); // four empty tables
    bytes.extend(1u32.to_le_bytes()); // one unit machine
    bytes.extend(1u64.to_le_bytes());
    bytes.extend([0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0]);
    bytes.extend(1u32.to_le_bytes()); // one block
    bytes.extend(1u64.to_le_bytes());
    bytes.extend(0u32.to_le_bytes()); // no parameters
    bytes.extend(4u32.to_le_bytes());
    for (id, tag, resource) in [(1u64, 188, 1u64), (2, 189, 1), (3, 190, 2), (4, 191, 2)] {
        bytes.extend(id.to_le_bytes());
        bytes.extend([0, 0, tag]);
        bytes.extend(resource.to_le_bytes());
        bytes.extend([0; 17]);
    }
    bytes.push(13); // return unit
    bytes.extend(1u64.to_le_bytes());
    bytes.extend(0u32.to_le_bytes());
    bytes
}

fn assert_separate_format(bytes: &[u8], reason: CodecError) {
    use terminal_codec::CanonicalTerminalArtifactEnvelopeError;

    assert_eq!(
        CanonicalTerminalArtifact::from_bytes(bytes).unwrap_err(),
        CanonicalTerminalArtifactError::Envelope(
            CanonicalTerminalArtifactEnvelopeError::InvalidMagic
        )
    );
    assert_eq!(terminal_codec::decode_module(bytes).unwrap_err(), reason);
    assert_eq!(
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(bytes).unwrap_err(),
        reason
    );

    // Also check the actual inner decoder of a portable artifact. The
    // semantic section must fail before any companion data is consulted.
    let mut envelope = b"PSIART\0\0\x05\0".to_vec();
    envelope.extend((bytes.len() as u64).to_le_bytes());
    envelope.extend(0u64.to_le_bytes()); // empty optimization section
    envelope.push(0); // no debug section
    envelope.extend(0u64.to_le_bytes()); // empty publication section
    envelope.extend(0u64.to_le_bytes()); // empty named mathematical exports
    envelope.extend(bytes);
    assert_eq!(
        CanonicalTerminalArtifact::from_bytes(&envelope).unwrap_err(),
        CanonicalTerminalArtifactError::Semantic(reason)
    );
}

#[test]
fn ordinary_loaders_refuse_synchronization_images_and_certificates() {
    use terminal_semantics::synchronization::{sync_executable as v1, sync_executable_v2 as v2};
    use v1::Instruction;
    use v2::Worker;

    let ranks = [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let linear = v1::encode(
        &[&[
            Instruction::Acquire(1),
            Instruction::Release(1),
            Instruction::Return,
        ]],
        ranks,
    )
    .unwrap();
    let nested = v2::encode(
        &[Worker::Try {
            lock: 1,
            success: &Worker::Release(1, &Worker::Return),
            failure: &Worker::Return,
        }],
        ranks,
    )
    .unwrap();

    for (format, reference, image, reason) in [
        (
            1,
            "acquire:1 release:1 return\n",
            linear.executable,
            CodecError::InvalidMagic,
        ),
        (
            2,
            "try:1 release:1 return return\n",
            nested.executable,
            CodecError::InvalidMagic,
        ),
        (
            3,
            "acquire:1 release:1 complete:2 wait:2 return\n",
            saved_sync_image(),
            CodecError::UnsupportedFormatMarker(321),
        ),
    ] {
        assert_separate_format(&image, reason);
        let mut certificate = b"PSICERT\x03".to_vec();
        certificate.extend(ranks);
        certificate.push(format);
        certificate.extend([1; 16]); // generation
        certificate.extend(reference.bytes().flat_map(|b| [1, b]));
        certificate.push(0);
        certificate.extend(image);
        assert_separate_format(&certificate, CodecError::InvalidMagic);
    }
}
