//! Track which effects a verified translator would have to account for.
//! This inventory neither grants execution authority nor certifies any artifact.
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

fn operation_family(name: &str, op: &OperationKind) -> &'static str {
    match op {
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
                    arguments: vec![],
                    erased_arguments: vec![],
                    erased_proof_arguments: vec![],
                    structural_arguments: vec![],
                    claim_transfers: vec![],
                    requirement_obligations: vec![],
                    crash_continuations: vec![],
                },
                "{name}"
            );
        }
    }
}

#[test]
fn saved_unit_calls_match_the_lean_fixture_graphs() {
    check_unit_graph(programs::UNREACHED_DEFAULT, &[&[], &[]]);
    check_unit_graph(programs::UNREACHED_HELPER, &[&[3], &[], &[]]);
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
