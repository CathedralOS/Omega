//! Exercise caller substitution without building the compiler or running a backend.
//! Each leaf reads storage passed through a common dispatcher by disjoint chains.
use super::super::default_requirement_tests::{machine, types};
use super::*;
use crate::module_analyses::ModuleAnalyses;
use semantic_vocabulary::OperationId;
use terminal_psi::{
    Block, BoundaryParameterKind, OperationResult, StructuralAccess, StructuralArgument,
};

fn forwarding_machine(identity: u64, targets: std::ops::Range<u64>) -> TerminalMachine {
    let mut body = machine();
    body.id = MachineId::new(identity).unwrap();
    body.contract.parameter_order = vec![BoundaryParameterKind::Structural];
    let mut block = Block::plain(
        body.entry,
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new(),
        },
    );
    for (index, target) in targets.enumerate() {
        block.operations.push(Operation::unsuspended(
            OperationId::new(index as u64 + 1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: MachineId::new(target).unwrap(),
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: vec![StructuralArgument {
                    place: body.contract.structural_parameters[0].place,
                    path: Vec::new(),
                    access: StructuralAccess::MutableBorrow,
                }],
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        ));
    }
    body.blocks.push(block);
    body
}

fn caller_graph(width: u64, depth: u64, leaves: u64) -> TerminalModule {
    let dispatcher = width * depth + 1;
    let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
    module.types.structural_types = types(8);
    for identity in 1..dispatcher {
        let target = if identity % depth == 0 {
            dispatcher
        } else {
            identity + 1
        };
        module
            .machines
            .push(forwarding_machine(identity, target..target + 1));
    }
    let targets = dispatcher + 1..dispatcher + 1 + leaves;
    module
        .machines
        .push(forwarding_machine(dispatcher, targets.clone()));
    for target in targets {
        module.machines.push(forwarding_machine(target, 0..0));
    }
    module
}

fn with_permissions<ResultValue>(
    module: &TerminalModule,
    check: impl FnOnce(&mut Permissions<'_, '_>) -> ResultValue,
) -> ResultValue {
    let analyses = ModuleAnalyses::new(module).unwrap();
    let kind = DescriptorSlotKind::BorrowedStorage;
    let graph = analyses
        .descriptor_closure(kind, module.machines.iter().map(|body| body.id))
        .unwrap();
    let mut context = PermissionsContext {
        shared_callers: (0..256).map(|_| std::cell::RefCell::default()).collect(),
        unrestricted: UnrestrictedBranches::new(module.machines.len()),
        module,
        any_scalar_rules: false,
        governed_scalars: GovernedScalars::new(module),
        graph: graph.view(),
        checked_boundaries: Default::default(),
        routed_providers: Vec::new(),
        review_members: Vec::new(),
        private_helpers: Vec::new(),
        by_id: graph.iter().collect(),
        declarations: module
            .machines
            .iter()
            .map(|body| (body, body.blocks.iter().collect()))
            .collect(),
        incoming: Vec::new(),
    };
    context.by_id.sort_unstable_by_key(|row| row.id);
    for caller in &context.by_id {
        for (position, call) in caller.known_invocations() {
            context.incoming.push((
                call.callee().unwrap(),
                caller.id,
                *position,
                call.owner,
                IncomingAccess::Direct(Ok(None), call.actual_inputs()),
            ));
        }
    }
    context.incoming.sort_unstable_by_key(|row| row.0);
    context.unrestricted.parameters = BareParameters::new(&context);
    let analysis = analyses.analysis(kind, &graph);
    let states = crate::descriptors::dataflow::engine::PermissionStates::new(&analysis);
    let mut permissions = Permissions::new(&context, analysis.with_permission_states(&states));
    check(&mut permissions)
}

fn measure(module: &TerminalModule, leaves: usize) -> (std::time::Duration, usize) {
    with_permissions(module, |permissions| {
        let mut misses = 0;
        let start = std::time::Instant::now();
        for leaf in module.machines.iter().rev().take(leaves) {
            permissions
                .subject(
                    Subject {
                        machine: leaf.id,
                        position: (leaf.entry, 0),
                        source: DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                            source: leaf.contract.structural_parameters[0].place,
                            projection: Projection::new(&[]),
                        }),
                        active_principal: true,
                        public_input: None,
                    },
                    AccessOperation::Read,
                    true,
                    Vec::new(),
                )
                .unwrap();
            // Each local miss inserts exactly one distinct subject before the
            // per-machine reset performed by the production validator.
            misses += permissions.subject_callers.rows.len();
            permissions.subject_callers.clear();
            permissions.analysis.release_storage_snapshots();
        }
        (start.elapsed(), misses)
    })
}

#[test]
fn shared_callers_are_resolved_once_per_judgment() {
    let module = caller_graph(3, 4, 5);
    // Each leaf checks its own original access. Its dispatcher input and
    // every chain are proved once per validation, across all call sites.
    for _ in 0..2 {
        assert_eq!(measure(&module, 5).1, 3 * 4 + 1 + 5);
    }
}

#[test]
fn benchmark_permission_callers() {
    let module = caller_graph(32, 32, 128);
    let mut samples = Vec::new();
    for _ in 0..9 {
        let (elapsed, misses) = measure(&module, 128);
        assert_eq!(misses, 32 * 32 + 1 + 128);
        samples.push(elapsed.as_secs_f64() * 1000.0);
        eprintln!("caller misses={misses} elapsed={elapsed:?}");
    }
    samples.sort_by(f64::total_cmp);
    eprintln!(
        "caller ms min={:.3} avg={:.3} max={:.3}",
        samples[0],
        samples.iter().sum::<f64>() / samples.len() as f64,
        samples.last().unwrap()
    );
}

#[test]
fn direct_edges_survive_machine_reset_but_keep_the_executing_principal() {
    let module = caller_graph(2, 2, 1);
    let leaf = module.machines.last().unwrap();
    let mut subject = Subject {
        machine: leaf.id,
        position: (leaf.entry, 0),
        source: DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
            source: leaf.contract.structural_parameters[0].place,
            projection: Projection::new(&[]),
        }),
        active_principal: true,
        public_input: None,
    };
    with_permissions(&module, |permissions| {
        let direct = permissions.callers(&subject).unwrap();
        assert_eq!(direct.subjects.len(), 1);
        assert!(direct.subjects[0].active_principal);
        let first = permissions.subject_callers.get(&subject).unwrap().clone();
        permissions.subject_callers.clear();
        permissions.analysis.release_storage_snapshots();
        let repeated = permissions.callers(&subject).unwrap();
        assert!(repeated.subjects == direct.subjects);
        assert!(std::sync::Arc::ptr_eq(
            &first,
            permissions.subject_callers.get(&subject).unwrap()
        ));

        subject.active_principal = false;
        let captured = permissions.callers(&subject).unwrap();
        assert_eq!(captured.subjects.len(), 1);
        assert!(!captured.subjects[0].active_principal);
    });
}

// Each access fans back through the same recursive forwarding component.
// The dispatcher calls the first forwarding machine as well as each leaf.
#[test]
fn repeated_caller_closure() {
    let mut module = caller_graph(1, 384, 128);
    let dispatcher = &mut module.machines[384];
    let mut recursive_call = dispatcher.blocks[0].operations[0].clone();
    recursive_call.id = OperationId::new(129).unwrap();
    let OperationKind::CallUnit { callee, .. } = &mut recursive_call.kind else {
        unreachable!()
    };
    *callee = MachineId::new(1).unwrap();
    dispatcher.blocks[0].operations.push(recursive_call);
    for _ in 0..5 {
        let (elapsed, misses) = measure(std::hint::black_box(&module), 128);
        eprintln!("recursive callers misses={misses} elapsed={elapsed:?}");
        assert_eq!(misses, 385 + 1 + 128);
    }
}

// The leaf and dispatcher share an unrestricted path binding. The
// caller still has its own domain, and its refusal must survive reuse.
#[test]
fn projected_forwarding_preserves_the_callers_domain_error() {
    let mut module = caller_graph(1, 1, 2);
    let caller = module.machines[0].id;
    module.machines[0].contract.structural_parameters[0]
        .qualifications
        .push(StructuralDomainId::new(1).unwrap());
    with_permissions(&module, |permissions| {
        for leaf in &module.machines[2..] {
            let result = permissions.subject(
                Subject {
                    machine: leaf.id,
                    position: (leaf.entry, 0),
                    source: DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source: leaf.contract.structural_parameters[0].place,
                        projection: Projection::new(&[StructuralPathSegment::FixedIndex(3)]),
                    }),
                    active_principal: true,
                    public_input: None,
                },
                AccessOperation::Read,
                true,
                Vec::new(),
            );
            assert_eq!(
                result,
                Err(failure(caller, "memory access names an absent domain"))
            );
            assert!(!permissions.unrestricted_bindings.is_empty());
        }
    });
}

// Each access reaches the same typed parameter at several call sites.
// Different elements still need distinct path and backing judgments.
#[test]
fn projected_forwarding_fanout() {
    let mut module = caller_graph(1, 32, 1);
    module.types.structural_types = types(64);
    for caller in &mut module.machines[..32] {
        let operations = &mut caller.blocks[0].operations;
        for identity in 2..=8 {
            let mut invocation = operations[0].clone();
            invocation.id = OperationId::new(identity).unwrap();
            operations.push(invocation);
        }
    }
    let leaf = module.machines.last().unwrap();
    let mut samples = Vec::new();
    for _ in 0..5 {
        let elapsed = with_permissions(std::hint::black_box(&module), |permissions| {
            let start = std::time::Instant::now();
            for index in 0..=64 {
                let result = permissions.subject(
                    Subject {
                        machine: leaf.id,
                        position: (leaf.entry, 0),
                        source: DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                            source: leaf.contract.structural_parameters[0].place,
                            projection: Projection::new(&[StructuralPathSegment::FixedIndex(
                                index,
                            )]),
                        }),
                        active_principal: true,
                        public_input: None,
                    },
                    AccessOperation::Read,
                    true,
                    Vec::new(),
                );
                if index == 64 {
                    assert_eq!(
                        result,
                        Err(failure(leaf.id, "memory access backing path is unresolved"))
                    );
                } else {
                    result.unwrap();
                }
            }
            start.elapsed().as_secs_f64() * 1000.0
        });
        samples.push(elapsed);
    }
    samples.sort_by(f64::total_cmp);
    println!(
        "projection ms min={:.3} avg={:.3} max={:.3}",
        samples[0],
        samples.iter().sum::<f64>() / samples.len() as f64,
        samples.last().unwrap()
    );
}
