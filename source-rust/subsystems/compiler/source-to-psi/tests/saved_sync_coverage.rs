//! Track which effects a verified translator would have to account for.
//! This inventory neither grants execution authority nor certifies any artifact.
#[path = "../../../../../tests/support/fixture_repository.rs"]
mod fixture_repository;
#[path = "../../../../../tests/support/provider_choice_programs.rs"]
mod programs;

use std::collections::{BTreeMap, BTreeSet};
use terminal_codec::{CanonicalTerminalArtifact, CanonicalTerminalArtifactError, CodecError};
use terminal_psi::{OperationKind, TargetMachineCallable, Terminator};
use terminal_semantics::callable_values::boundary_call_reach;
use terminal_semantics::static_reach::direct_machine_service_reach;

fn unsupported_kind(name: &str, op: &OperationKind) -> &'static str {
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
    let mut unsupported = BTreeMap::<&str, usize>::new();
    let mut returns = 0;
    let mut services = BTreeSet::new();
    let mut dormant = BTreeMap::<&str, usize>::new();
    // Scan every retained block. Machine reach overapproximates block reach.
    for machine in &module.machines {
        let reached = reach.reached_machines.contains(&machine.id);
        let kinds = if reached {
            services.extend(direct_machine_service_reach(module, machine).unwrap());
            &mut unsupported
        } else {
            &mut dormant
        };
        for block in &machine.blocks {
            for op in &block.operations {
                let kind = unsupported_kind(name, &op.kind);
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
        "{name} machines={} reachable={} boundary_demand={boundaries} direct_services={services:?} reached_unit_returns={returns} unsupported={unsupported:?} outside_reach={dormant:?}",
        module.machines.len(),
        reach.reached_machines.len()
    );
    assert!(
        services.is_empty(),
        "{name} now needs direct services {services:?}"
    );
    assert!(reach.reached_machines.contains(&entry), "{name}");
    assert_eq!(
        unsupported.keys().copied().collect::<Vec<_>>(),
        expected,
        "{name}"
    );
    // A return-only entry has no synchronization operations. It still
    // retains extra machine declarations and is outside the saved profile.
    if unsupported.is_empty() {
        assert_eq!(returns, 1);
        assert!(module.machines.len() > 1);
    }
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
