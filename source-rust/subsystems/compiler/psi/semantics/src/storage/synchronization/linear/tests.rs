//! Exercise the Psi producer and diagnostics, including composition across an
//! installed provider. Kernel-only tests cannot catch empty live snapshots.
use super::*;
use crate::module_analyses::tests::machine;
use semantic_vocabulary::{BlockId, EdgeId, PlaceId, StructuralTypeId, Termination};
use terminal_psi::{
    Operation, OperationKind, OperationResult, StructuralAccess, StructuralArgument,
    StructuralMultiplicity, StructuralOperationResult, StructuralParameterDeclaration,
    StructuralTypeDeclaration, StructuralTypeShape, Terminator,
};

fn module_with_token(name: &str) -> TerminalModule {
    let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
    let mut identities = module.identities.into_builder();
    let mut body = machine(1, vec![]);
    for (position, name) in [name, "toolchain::Lock"].into_iter().enumerate() {
        let identity = identities.intern(name);
        let raw = position as u64 + 1;
        let structural_type = StructuralTypeId::new(raw).unwrap();
        let multiplicity = if position == 0 {
            StructuralMultiplicity::Linear
        } else {
            StructuralMultiplicity::Affine
        };
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: identity,
                identity,
                id: structural_type,
                owns_linear_claim: position == 0,
                multiplicity,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                quotient_carrier: None,
                scalar_restriction: None,
                requires: vec![],
                shape: StructuralTypeShape::Opaque,
            });
        body.contract
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place: PlaceId::new(raw).unwrap(),
                position: position as u32,
                structural_type,
                multiplicity,
                access: if position == 0 {
                    StructuralAccess::Owned
                } else {
                    StructuralAccess::SharedBorrow
                },
                qualifications: vec![].into(),
                projected_qualifications: vec![].into(),
                additional_input_qualifications: vec![].into(),
            });
    }
    module.identities = identities.build();
    module.machines = vec![body, machine(2, vec![])];
    module
}

fn verdict(module: &TerminalModule) -> Option<ProgressFailure> {
    token_wait_failure(
        module,
        Some(module.machines[0].id.into()),
        ProgressScope::Executable,
        |_| None,
    )
    .map(|failure| failure.cause)
}

#[test]
fn recoverable_crash_requires_an_actual_core_token() {
    for (name, expected) in [
        ("other::Guard", None),
        ("toolchain::Guard", Some(ProgressFailure::TokenCrash)),
        (
            "toolchain::ChannelReceiver",
            Some(ProgressFailure::TokenCrash),
        ),
    ] {
        let mut module = module_with_token(name);
        module.machines[0].blocks[0].terminator = Terminator::Crash {
            edge: EdgeId::new(1).unwrap(),
            cause: semantic_vocabulary::CrashCause::Trap,
            site_guard: vec![],
            frontier_lower_bound: vec![],
        };
        assert_eq!(verdict(&module), expected);
    }
}

#[test]
fn a_loop_cannot_keep_an_obligation_or_receiver_without_a_rank() {
    for name in ["toolchain::Obligation", "toolchain::ChannelReceiver"] {
        let mut module = module_with_token(name);
        module.machines[0].contract.termination = Termination::NoGuarantee;
        module.machines[0].blocks[0].terminator = Terminator::Jump {
            edge: EdgeId::new(1).unwrap(),
            target: BlockId::new(1).unwrap(),
            arguments: vec![].into(),
            erased_arguments: vec![].into(),
            erased_proof_arguments: vec![].into(),
            structural_arguments: vec![].into(),
            cleanup_actions: vec![].into(),
        };
        assert_eq!(verdict(&module), Some(ProgressFailure::TokenBackEdge));
    }
}

fn acquire() -> Operation {
    Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place: PlaceId::new(3).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Linear,
            qualifications: vec![].into(),
            projected_qualifications: vec![].into(),
            additional_input_qualifications: vec![].into(),
            qualification_establishments: vec![].into(),
            claims: vec![].into(),
        })),
        OperationKind::CallStructural {
            callee: MachineId::new(2).unwrap(),
            structural_arguments: vec![StructuralArgument::whole(
                PlaceId::new(2).unwrap(),
                StructuralAccess::SharedBorrow,
            )]
            .into(),
            claim_transfers: vec![].into(),
            requirement_obligations: vec![].into(),
            crash_continuations: vec![].into(),
            selected_evidence: vec![].into(),
        },
    )
}

#[test]
fn only_a_receiving_call_can_bind_symbolic_resources() {
    let mut module = module_with_token("toolchain::Guard");
    module.machines[0].blocks[0].operations.push(acquire());
    let summary = component_tokens(&module, module.machines[0].id);
    assert_eq!(summary.invocation_scope(), ProgressScope::OpenInterface);
    assert!(summary.verify(&module).is_none());
    assert_eq!(verdict(&module), Some(ProgressFailure::TokenAlias));
}

#[test]
fn an_imported_wait_is_checked_against_the_callers_mask() {
    let mut provider = module_with_token("toolchain::Guard");
    provider.machines[0].blocks[0].operations.push(acquire());
    let summary = Arc::new(component_tokens(&provider, provider.machines[0].id));
    let mut receiver = module_with_token("toolchain::InterruptMaskGuard");
    receiver.machines[0].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(7).unwrap(),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: BoundaryMachineId::new(1).unwrap(),
                arguments: vec![].into(),
                structural_arguments: vec![].into(),
                completion_receipts: vec![].into(),
                requirement_obligations: vec![].into(),
            },
        ));
    let failure = token_wait_failure(
        &receiver,
        Some(receiver.machines[0].id.into()),
        ProgressScope::Executable,
        |_| Some(TokenCall::Imported(summary.clone())),
    )
    .unwrap();
    assert_eq!(failure.operation.get(), 7);
    assert_eq!(failure.cause, ProgressFailure::MaskedWait);
}

#[test]
fn a_sparse_callee_retains_the_callers_guard_until_consumption() {
    let mut module = module_with_token("toolchain::Guard");
    let mut callee = machine(29, vec![]);
    callee.blocks[0].terminator = Terminator::Crash {
        edge: EdgeId::new(1).unwrap(),
        cause: semantic_vocabulary::CrashCause::Trap,
        site_guard: vec![],
        frontier_lower_bound: vec![],
    };
    let call = |operation, callee, structural_arguments| {
        Operation::unsuspended(
            OperationId::new(operation).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: MachineId::new(callee).unwrap(),
                arguments: vec![].into(),
                erased_arguments: vec![].into(),
                erased_proof_arguments: vec![].into(),
                structural_arguments,
                claim_transfers: vec![].into(),
                requirement_obligations: vec![].into(),
                crash_continuations: vec![].into(),
            },
        )
    };
    module.machines.push(callee);
    module.machines[0].blocks[0].operations = vec![call(2, 29, vec![].into())].into();
    assert_eq!(verdict(&module), Some(ProgressFailure::TokenCrash));
    module.machines[0].blocks[0].operations.insert(
        0,
        call(
            1,
            2,
            vec![StructuralArgument::whole(
                PlaceId::new(1).unwrap(),
                StructuralAccess::Owned,
            )]
            .into(),
        ),
    );
    assert_eq!(verdict(&module), None);
}

#[test]
fn an_ambiguous_import_fails_at_the_receiving_operation() {
    let mut module = module_with_token("toolchain::Permit");
    module.machines[0].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(9).unwrap(),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: BoundaryMachineId::new(1).unwrap(),
                arguments: vec![].into(),
                structural_arguments: vec![].into(),
                completion_receipts: vec![].into(),
                requirement_obligations: vec![].into(),
            },
        ));
    let failure = token_wait_failure(
        &module,
        Some(module.machines[0].id.into()),
        ProgressScope::Executable,
        |_| Some(TokenCall::UnresolvedImport),
    )
    .unwrap();
    assert_eq!(failure.operation.get(), 9);
    assert_eq!(failure.cause, ProgressFailure::UnprovedImport);
}

#[test]
fn fallible_wait_wake_boundary_reports_recoverable_crash_before_unchecked_wait_wake() {
    use semantic_vocabulary::{BoundaryCompletion, BoundaryRequirementKind, CrashCause, ServiceId};
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        CheckedBoundaryCallable, CheckedBoundaryExecution, CheckedMachineDeclaration,
        CrashRouteBucket, CrashRouteGuard, NominalDeclarationIdentity, TerminalIdentityIndex,
    };

    let run_case = |has_trap_crash: bool| {
        let mut module = module_with_token("toolchain::Guard");
        let boundary_id = BoundaryMachineId::new(1).unwrap();
        let identity = TerminalIdentityIndex::ABSENT;
        let declaration = CheckedBoundaryCallable {
            service_declaration: [1; 32],
            source: CheckedMachineDeclaration {
                crypto_round: None,
                machine: NominalDeclarationIdentity::new(identity),
                state: NominalDeclarationIdentity::new(identity),
                semantic_declaration: identity,
                parameter_types: Vec::new(),
                callable: identity,
                result_type: identity,
                contract: [2; 32],
                published_may_suspend: false,
                published_may_block: true,
                specialization: None,
            },
            execution: CheckedBoundaryExecution::Provider,
            method_arguments: Vec::new(),
            operational_dependencies: None,
        };
        let boundary = BoundaryMachineDeclaration {
            id: boundary_id,
            declaration: Some(declaration),
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity,
            owner: NominalDeclarationIdentity::new(identity),
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            scalar_secret_parameters: Vec::new(),
            crash_routes: if has_trap_crash {
                vec![CrashRouteBucket {
                    cause: CrashCause::Trap,
                    alternatives: vec![CrashRouteGuard::Truth],
                }]
            } else {
                Vec::new()
            },
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Unit,
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: vec![ServiceId::new(1).unwrap()],
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        };
        module.interfaces.boundary_machines.push(boundary);
        module.machines[0].blocks[0]
            .operations
            .push(Operation::unsuspended(
                OperationId::new(12).unwrap(),
                OperationResult::Unit,
                OperationKind::BoundaryCall {
                    boundary: boundary_id,
                    arguments: vec![].into(),
                    structural_arguments: vec![].into(),
                    completion_receipts: vec![].into(),
                    requirement_obligations: vec![].into(),
                },
            ));
        token_wait_failure(
            &module,
            Some(module.machines[0].id.into()),
            ProgressScope::Executable,
            |_| Some(TokenCall::PendingProvider),
        )
        .map(|failure| failure.cause)
    };

    // Recoverable trap on a blocking WaitWake boundary reports TokenCrash first.
    assert_eq!(run_case(true), Some(ProgressFailure::TokenCrash));
    // Without a trap route, holding a guard across unchecked WaitWake reports UnprovedExternal.
    assert_eq!(run_case(false), Some(ProgressFailure::UnprovedExternal));
}
