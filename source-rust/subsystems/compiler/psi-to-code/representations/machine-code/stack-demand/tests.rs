// Unit tests for physical stack demand composition, fail-closed error cases, hosted propagation, and deep DFS.

use super::*;
use semantic_vocabulary::{MachineId, OperationId};
use target::NativeTarget;
use target_vocabulary::CallSiteOwner;
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

type Error = StackDemandError;

fn machine(id: u64) -> MachineId {
    MachineId::new(id).unwrap()
}

fn program() -> PhysicalStackProgram {
    PhysicalStackProgram {
        psi: TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([5; 32]),
        },
        target: NativeTarget::linux_x64(),
        entry: machine(1),
        functions: vec![
            PhysicalStackFunction {
                machine: machine(1),
                local: LocalStackExtent::Finite(32),
                calls: vec![PhysicalStackCall {
                    target: machine(2),
                    owner: CallSiteOwner::Operation(OperationId::new(3).unwrap()),
                    caller_live_bytes: 48,
                }],
                foreign_calls: vec![],
            },
            PhysicalStackFunction {
                machine: machine(2),
                local: LocalStackExtent::Finite(64),
                calls: vec![],
                foreign_calls: vec![],
            },
        ],
    }
}

#[test]
fn cohort_demand_preserves_the_compiled_primary_through_entry_costs() {
    let mut program = program();
    let root = StackEntry::Cohort {
        primary: machine(1),
        member: machine(2),
    };
    let member = derive_physical_stack_demand(&program, root, vec![]).unwrap();
    assert_eq!(member.root(), root);
    assert_eq!(member.entry(), machine(2));
    assert_eq!(member.ceiling_bytes(), Some(64));
    assert_eq!(member.clone().with_entry_cost(16, 16).unwrap().root(), root);

    // The member can also be compiled as a standalone program. Equal byte
    // counts and traversal roots do not make the measurements interchangeable.
    program.entry = machine(2);
    let standalone =
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(2)), vec![]).unwrap();
    assert_eq!(standalone.entry(), member.entry());
    assert_eq!(standalone.ceiling_bytes(), member.ceiling_bytes());
    assert_ne!(standalone, member);
    assert!(matches!(
        derive_physical_stack_demand(&program, root, vec![]),
        Err(Error::DifferentEntry { .. })
    ));
}

#[test]
fn an_independent_worker_needs_a_call_graph_resolved_for_its_own_entry() {
    let program = program();
    // The worker has a perfectly good physical frame. That alone cannot
    // reuse the targets resolved for a different caller's machine arguments.
    assert_eq!(
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(2)), vec![]),
        Err(Error::DifferentEntry {
            measured: machine(1),
            requested: machine(2)
        })
    );
}

#[test]
fn reachable_hosted_instructions_keep_their_frame_and_require_the_loader_stack() {
    let mut program = program();
    program.target = NativeTarget::macos_arm64();
    program.functions[1].local = LocalStackExtent::HostedInstruction { known_bytes: 688 };
    let reachable =
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]).unwrap();
    assert_eq!(reachable.known_stack_bytes(), 48 + 688);
    assert_eq!(reachable.ceiling_bytes(), None);
    assert!(reachable.requires_host_stack());
    assert!(reachable.same_stack_supply().is_none());
    assert!(reachable.hosted_native_bindings().is_empty());

    program.functions[0].calls.clear();
    let unrelated =
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]).unwrap();
    assert_eq!(unrelated.ceiling_bytes(), Some(32));
    assert!(!unrelated.requires_host_stack());
}

#[test]
fn physical_frames_compose_before_bytes_exist_and_hosted_demand_remains_unbounded() {
    let mut program = program();
    let demand =
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]).unwrap();
    assert_eq!(demand.ceiling_bytes(), Some(112));
    assert_eq!(demand.contributing_machines(), [machine(1), machine(2)]);
    let entry = demand.with_entry_cost(24, 32).unwrap();
    assert_eq!(entry.ceiling_bytes(), Some(136));
    assert_eq!(entry.stack_alignment(), 32);
    program.functions[1]
        .foreign_calls
        .push(PhysicalForeignStackCall {
            owner: CallSiteOwner::Operation(OperationId::new(4).unwrap()),
            caller_live_bytes: 80,
            extent: ForeignStackExtent::Hosted {
                receipt: Some([7; 32]),
            },
            invoked_callbacks: vec![],
        });
    let hosted =
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]).unwrap();
    assert_eq!(hosted.known_stack_bytes(), 128);
    assert_eq!(hosted.ceiling_bytes(), None);
    assert!(hosted.hosted_native_bindings().contains(&[7; 32]));
    program.functions[1].foreign_calls[0].extent =
        ForeignStackExtent::CompilerImport(target_vocabulary::CompilerImport::WindowsProcessExit);
    assert_eq!(
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]),
        Err(Error::ConflictingTerminalStackEvidence(machine(1)))
    );
    program.target = target::TargetProfile::WindowsX64.native_target();
    let compiler_import =
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]).unwrap();
    assert_eq!(compiler_import.ceiling_bytes(), None);
    assert!(compiler_import.hosted_native_bindings().is_empty());
    program.functions[1].foreign_calls[0].extent = ForeignStackExtent::Hosted { receipt: None };
    assert_eq!(
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]),
        Err(Error::InvalidPrivateFunctionIdentity)
    );
}

#[test]
fn missing_cyclic_and_unaccounted_calls_never_become_zero_demand() {
    let original = program();
    let mut changed = original.clone();
    changed.functions[1].local = LocalStackExtent::Unaccounted;
    assert_eq!(
        derive_physical_stack_demand(&changed, StackEntry::Primary(machine(1)), vec![]),
        Err(Error::UnaccountedTerminalStack(machine(2)))
    );
    changed = original.clone();
    changed.functions[1].calls = vec![PhysicalStackCall {
        target: machine(1),
        owner: CallSiteOwner::Operation(OperationId::new(5).unwrap()),
        caller_live_bytes: 64,
    }];
    assert_eq!(
        derive_physical_stack_demand(&changed, StackEntry::Primary(machine(1)), vec![]),
        Err(Error::TerminalStackCycle(machine(1)))
    );
    changed = original;
    changed.functions.pop();
    assert_eq!(
        derive_physical_stack_demand(&changed, StackEntry::Primary(machine(1)), vec![]),
        Err(Error::UnknownInternalCallTarget {
            caller: machine(1),
            target: machine(2)
        })
    );
}

#[test]
fn a_foreign_stack_promise_is_bound_to_its_selected_execution_and_composes_with_the_caller() {
    use target::TargetProfile;
    use target_vocabulary::{NativeBindingExecution, NativeBindingStack};

    let execution = NativeBindingExecution::from_commitments([3; 32], [4; 32], [5; 32]).unwrap();
    let profile = TargetProfile::UefiX64;
    assert!(NativeBindingStack::for_requirement(profile, execution, 0).is_err());
    let bound = NativeBindingStack::for_requirement(profile, execution, 96).unwrap();
    let another_calling =
        NativeBindingExecution::from_commitments([3; 32], [4; 32], [6; 32]).unwrap();
    assert_ne!(
        bound.commitment(),
        NativeBindingStack::for_requirement(profile, another_calling, 96)
            .unwrap()
            .commitment()
    );

    let mut program = program();
    program.functions[1]
        .foreign_calls
        .push(PhysicalForeignStackCall {
            owner: CallSiteOwner::Operation(OperationId::new(4).unwrap()),
            caller_live_bytes: 80,
            extent: ForeignStackExtent::from_native_binding(bound, execution.receipt()),
            invoked_callbacks: vec![],
        });
    let demand =
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]).unwrap();
    assert_eq!(demand.ceiling_bytes(), Some(48 + 80 + 96));
    assert!(demand.admitted_contribution_commitments().contains(
        &provider_stack_contribution::SameStackContributionCommitment::from_digest(
            bound.commitment()
        )
    ));
}

#[test]
fn a_component_that_reaches_a_hosted_binding_passes_its_unbounded_frames_to_the_caller() {
    use provider_stack_contribution::{
        SameStackContributionAdmissionCandidate, SameStackContributionAdmissionReceiptId,
        SameStackProviderPlanCommitment, admit_same_stack_contribution,
    };

    let plan = SameStackProviderPlanCommitment::from_digest([9; 32]);
    let requirement = terminal_psi::TerminalIdentityIndex(1);
    let finite = admit_same_stack_contribution(
        SameStackContributionAdmissionCandidate {
            provider_plan_report_identity: 11,
            provider_plan_commitment: plan,
            requirement_identity: requirement,
            receipt: SameStackContributionAdmissionReceiptId::from_normalized_identity(12).unwrap(),
            bytes: 96,
            alignment: 16,
        },
        11,
        plan,
        requirement,
    )
    .unwrap();
    let hosted = finite.clone().with_hosted_foreign_frames([[7; 32]]);
    assert_ne!(hosted.commitment(), finite.commitment());
    assert_eq!(hosted.bytes(), 96);

    let mut program = program();
    let call = |contribution| PhysicalForeignStackCall {
        owner: CallSiteOwner::Operation(OperationId::new(4).unwrap()),
        caller_live_bytes: 80,
        extent: ForeignStackExtent::Admitted(contribution),
        invoked_callbacks: vec![],
    };
    program.functions[1].foreign_calls.push(call(finite));
    let bounded =
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]).unwrap();
    assert_eq!(bounded.ceiling_bytes(), Some(48 + 80 + 96));

    program.functions[1].foreign_calls[0] = call(hosted);
    let caller =
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]).unwrap();
    // The component's own frames stay counted; its hosted frames make the
    // caller hosted instead of disappearing behind a finite contribution.
    assert_eq!(caller.known_stack_bytes(), 48 + 80 + 96);
    assert_eq!(caller.ceiling_bytes(), None);
    assert!(caller.hosted_native_bindings().contains(&[7; 32]));
    assert_eq!(
        caller
            .same_stack_supply()
            .map(|(bytes, hosted)| (bytes, hosted.len())),
        Some((48 + 80 + 96, 1))
    );
}

#[test]
fn the_peak_path_follows_the_calls_that_set_the_ceiling() {
    let mut program = program();
    let demand =
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]).unwrap();
    assert_eq!(demand.peak_path(), [machine(1), machine(2)]);
    program.functions[0].local = LocalStackExtent::Finite(4096);
    let local =
        derive_physical_stack_demand(&program, StackEntry::Primary(machine(1)), vec![]).unwrap();
    assert_eq!(local.ceiling_bytes(), Some(4096));
    assert_eq!(local.peak_path(), [machine(1)]);
}

#[test]
fn a_fixed_step_charges_its_wrapper_to_the_caller_even_with_a_separate_worker_stack() {
    let mut program = program();
    let entry = program.entry;
    let root = &mut program.functions[0];
    root.foreign_calls.push(PhysicalForeignStackCall {
        owner: CallSiteOwner::Operation(OperationId::new(7).unwrap()),
        caller_live_bytes: 72,
        extent: ForeignStackExtent::FixedActivation {
            caller_bytes: Some(96),
        },
        invoked_callbacks: vec![],
    });
    let demand =
        derive_physical_stack_demand(&program, StackEntry::Primary(entry), vec![]).unwrap();
    assert_eq!(demand.ceiling_bytes(), Some(168));
    program.functions[0].foreign_calls[0].extent =
        ForeignStackExtent::FixedActivation { caller_bytes: None };
    assert_eq!(
        derive_physical_stack_demand(&program, StackEntry::Primary(entry), vec![]),
        Err(Error::UnaccountedTerminalStack(entry))
    );
}

#[test]
fn iterative_dfs_handles_deep_chains_and_diamond_memoization() {
    let depth = 1_500u64;
    let functions = (1..=depth)
        .map(|id| PhysicalStackFunction {
            machine: machine(id),
            local: LocalStackExtent::Finite(16),
            calls: if id < depth {
                vec![PhysicalStackCall {
                    target: machine(id + 1),
                    owner: CallSiteOwner::Operation(OperationId::new(id).unwrap()),
                    caller_live_bytes: 16,
                }]
            } else {
                vec![]
            },
            foreign_calls: vec![],
        })
        .collect();
    let deep = PhysicalStackProgram {
        psi: TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([9; 32]),
        },
        target: NativeTarget::linux_x64(),
        entry: machine(1),
        functions,
    };
    let demand =
        derive_physical_stack_demand(&deep, StackEntry::Primary(machine(1)), vec![]).unwrap();
    assert_eq!(demand.ceiling_bytes(), Some(depth * 16));
    assert_eq!(demand.peak_path().len(), depth as usize);
    assert_eq!(demand.contributing_machines().len(), depth as usize);
}
