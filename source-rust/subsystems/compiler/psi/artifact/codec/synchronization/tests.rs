// Unit tests for synchronization scanning and admission.

use super::admission::review_inventory;
use super::*;
use terminal_psi::OperationKind;

#[test]
fn declarations_do_not_authorize_suspension_or_unknown_tags() {
    assert!(reviewed(SynchronizationRow::MayBlock));
    for tag in u8::MIN..=u8::MAX {
        assert_eq!(reviewed(SynchronizationRow::Other(tag)), tag == 0);
        assert_eq!(
            reviewed_for_publication(SynchronizationRow::Other(tag)),
            matches!(tag, 0 | 141 | 142)
        );
    }
}

#[test]
fn checked_assembly_publishes_for_native_checking_but_remains_refused_for_psi() {
    let bytes = include_bytes!(
        "../../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    let mut module = artifact.semantic_module().clone();
    let machine = &mut module.machines[0];
    let machine_id = machine.id.get();
    machine.blocks[0]
        .operations
        .push(terminal_psi::Operation::unsuspended(
            semantic_vocabulary::OperationId::new(999).unwrap(),
            terminal_psi::OperationResult::Unit,
            OperationKind::RegisterAccess {
                service: None,
                event: terminal_psi::RegisterAccessEvent::CpuPause,
            },
        ));
    assert!(admit_psi_publication(&module).is_ok());
    assert_eq!(
        first_unreviewed_publication_row(&module, module.entry),
        None
    );
    assert_eq!(
        first_unreviewed_row(&module, module.entry),
        Some((machine_id, 141))
    );
}

#[test]
fn serial_assembly_fences_require_the_catalog_target_and_no_service() {
    use terminal_psi::{MemoryFenceKind, RegisterAccessEvent, RegisterTargetApplicability};
    let bytes = include_bytes!(
        "../../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    let mut module = artifact.semantic_module().clone();
    let machine_id = module.machines[0].id.get();
    for kind in [
        MemoryFenceKind::Load,
        MemoryFenceKind::Store,
        MemoryFenceKind::Full,
        MemoryFenceKind::Aarch64Load,
        MemoryFenceKind::Aarch64Store,
        MemoryFenceKind::Aarch64Full,
    ] {
        let fence = |service| {
            terminal_psi::Operation::unsuspended(
                semantic_vocabulary::OperationId::new(999).unwrap(),
                terminal_psi::OperationResult::Unit,
                OperationKind::RegisterAccess {
                    service,
                    event: RegisterAccessEvent::MemoryFence { kind },
                },
            )
        };
        module.machines[0].blocks[0].operations.push(fence(None));
        for target in [
            RegisterTargetApplicability::Any,
            RegisterTargetApplicability::X86_64,
            RegisterTargetApplicability::Aarch64,
        ] {
            module.machines[0].assembly_target_requirement = target;
            assert_eq!(
                first_unreviewed_row(&module, module.entry),
                (target != kind.target()).then_some((machine_id, 141))
            );
        }
        module.machines[0].assembly_target_requirement = kind.target();
        let operations = &mut module.machines[0].blocks[0].operations;
        *operations.last_mut().unwrap() = fence(semantic_vocabulary::ServiceId::new(1));
        assert_eq!(
            first_unreviewed_row(&module, module.entry),
            Some((machine_id, 141))
        );
        module.machines[0].blocks[0].operations.pop();
    }
}

#[test]
fn package_fences_require_a_checked_envelope_and_cannot_be_published() {
    let bytes = include_bytes!(
        "../../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    let mut module = artifact.semantic_module().clone();
    module.entry = None;
    module.machines[0].blocks[0]
        .operations
        .push(terminal_psi::Operation::unsuspended(
            semantic_vocabulary::OperationId::new(999).unwrap(),
            terminal_psi::OperationResult::Unit,
            OperationKind::AtomicFence {
                ordering: terminal_psi::FenceOrdering::Publish,
            },
        ));
    review_inventory(&module).unwrap();
    assert!(
        admit_psi_publication(&module)
            .unwrap_err()
            .contains("tag 76")
    );
    assert_eq!(
        ClosedSynchronization::inspect(&module).admit_publication(),
        admit_psi_publication(&module)
    );
    module.entry = artifact.semantic_module().entry;
    assert!(
        ClosedSynchronization::inspect(&module)
            .admit_publication()
            .is_err()
    );
    module.entry = None;
    module.machines[0].declaration = None;
    assert!(review_inventory(&module).unwrap_err().contains("tag 76"));
}

#[test]
fn report_retains_first_obligation_and_counts_later_rows() {
    let mut report = SynchronizationReport::default();
    for tag in [0, 71, 255, 0, 72] {
        report.observe(tag);
    }
    assert_eq!(report.rows, 5);
    assert_eq!(report.obligations, 3);
    assert_eq!(report.first, Some((2, 71)));
}

#[test]
fn no_entry_never_means_no_obligations() {
    let module = crate::ClosedTerminalModule::new(TerminalModule::declarations()).unwrap();
    let decoded =
        crate::ClosedTerminalModule::from_semantic_bytes(module.semantic_bytes()).unwrap();
    let expected = "psisync-v6.1 report rows=1 obligations=1 first_row=1 first_tag=255 map=ff";
    assert_eq!(module.synchronization_projection(), expected);
    assert_eq!(decoded.synchronization_projection(), expected);
    assert!(!module.requires_host_trust());
    assert!(decoded.requires_host_trust());
}

fn callback_inventory() -> TerminalModule {
    use semantic_vocabulary::{
        CallingDeclarationOwner, CallingSignatureId, StaticMachineBinderId, callback_requirement_id,
    };
    use terminal_psi::{
        CallingAbiDeclaration, CallingAbiStorage, CallingCallbackBinder,
        CallingSignatureDeclaration, CallingSignatureTelescope, TerminalCallbackApplication,
    };

    // Exercise the review predicate on an in-memory registrar with
    // one checked body. The fixture provides the actual BoundaryCall.
    let bytes = include_bytes!(
        "../../../../../../../tests/fixtures/providers/pass/source_provider_choices/reached_default.psi"
    );
    let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    let mut module = artifact.semantic_module().clone();
    module.entry = None;
    let inbound = &module.interfaces.boundary_machines[0];
    let name = inbound.identity;
    let requirement = module.identities.text(name).unwrap().to_owned();
    let body = module.machines[1].declaration.clone().unwrap();
    let owner = body.callable;
    let signature = CallingSignatureId::new(1).unwrap();
    module.interfaces.calling_signatures = vec![CallingSignatureDeclaration {
        boundary: inbound.id,
        application: Ok(signature),
    }];
    module.interfaces.calling_abi_signatures = vec![CallingAbiDeclaration {
        id: signature,
        requirement_identity: name,
        declaring_application: owner,
        operands: vec![],
        formals: vec![],
        default_eligible: true,
        physical_owner: Ok(CallingDeclarationOwner::TopLevelRequirement),
        storage: Ok(CallingAbiStorage {
            parameters: vec![],
            result: None,
            telescope: CallingSignatureTelescope {
                parameters: vec![],
                direct_callbacks: vec![],
                binders: vec![CallingCallbackBinder {
                    binder: StaticMachineBinderId::new(1).unwrap(),
                    requirement: callback_requirement_id(&requirement),
                    requirement_identity: name,
                    static_machine_ordinal: 0,
                    invokes_synchronously: false,
                }],
            },
        }),
    }];
    module.interfaces.callback_applications = vec![TerminalCallbackApplication {
        application_index: 0,
        registrar_machine: module.machines[0].id,
        registrar: module.machines[0].blocks[0].operations[0].id,
        static_machine_ordinal: 0,
        requirement: requirement.into(),
        calling_owner_application: module.identities.text(owner).unwrap().into(),
        boundary: Some(inbound.id),
        published_contract: inbound.declaration.as_ref().unwrap().source.contract,
        entry_admitted: true,
        body,
    }];
    module
}

#[test]
fn missing_installation_reports_the_failed_registration_obligation() {
    let mut module = callback_inventory();
    module.interfaces.boundary_machines[0]
        .declaration
        .as_mut()
        .unwrap()
        .execution = terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall;
    let review = ClosedSynchronization::inspect(&module).admit_publication();
    assert_eq!(review, admit_psi_publication(&module));
    let error = review.unwrap_err();
    assert!(
        error.contains("interrupt installation call has no checked registrar and slot record"),
        "{error}"
    );
}

#[test]
fn serial_entry_must_prove_reviewed_registrars_are_dormant() {
    let mut module = callback_inventory();
    let registrar = module.machines[0].id;
    let mut entry = module.machines[0].clone();
    entry.id = semantic_vocabulary::MachineId::new(3).unwrap();
    let root = Some(TargetMachineCallable::Machine(entry.id));
    entry.blocks[0].operations.clear();
    module.machines.push(entry);
    assert_eq!(first_unreviewed_row(&module, root), None);
    let registration_visible = |module: &TerminalModule| {
        let mut visible = false;
        visit_at(module, root, |_, row| {
            visible |= row == SynchronizationRow::Other(152)
        });
        visible
    };
    assert!(!registration_visible(&module));
    module.interfaces.callback_applications[0].entry_admitted = false;
    assert!(registration_visible(&module));
    assert_eq!(first_unreviewed_row(&module, root), Some((0, 152)));
    module.interfaces.callback_applications[0].entry_admitted = true;
    let mut call = module.machines[0].blocks[0].operations[0].clone();
    call.kind = OperationKind::CallUnit {
        callee: registrar,
        arguments: vec![].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![].into(),
        claim_transfers: vec![].into(),
        requirement_obligations: vec![].into(),
        crash_continuations: vec![].into(),
    };
    module.machines[2].blocks[0].operations.push(call);
    assert!(registration_visible(&module));
    assert_eq!(first_unreviewed_row(&module, root), Some((0, 152)));
}

#[test]
fn policy_review_is_closed_under_direct_calls_and_cannot_enter_callbacks() {
    use semantic_vocabulary::MachineId;
    use terminal_psi::{CallingPolicyInstance, CallingPolicyRequest, ProofDeclarationId};

    let mut module = callback_inventory();
    let registrar = module.machines[0].id;
    let callback = module.machines[1].id;
    let root = MachineId::new(3).unwrap();
    let leaf = MachineId::new(4).unwrap();
    let direct = |callee| OperationKind::CallUnit {
        callee,
        arguments: vec![].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![].into(),
        claim_transfers: vec![].into(),
        requirement_obligations: vec![].into(),
        crash_continuations: vec![].into(),
    };
    let mut policy = module.machines[0].clone();
    policy.id = root;
    policy.blocks[0].operations[0].kind = direct(leaf);
    let mut helper = policy.clone();
    helper.id = leaf;
    helper.blocks[0].operations.clear();
    module.machines.extend([policy, helper]);
    let owner = module.interfaces.calling_abi_signatures[0].declaring_application;
    module.interfaces.calling_policy_requests = vec![CallingPolicyRequest {
        declaration: Ok(owner),
        display_name: "review".into(),
        instances: Ok(vec![CallingPolicyInstance {
            declaring_application: owner,
            policy_declaration: Ok(ProofDeclarationId(1)),
            policy: Ok(TargetMachineCallable::Machine(root)),
            signatures: Ok(vec![]),
        }]),
    }];
    // Only a declared root may run in the published program. Sharing
    // the same direct-call closure does not grant its helper an entry.
    let mut published = module.clone();
    published.entry = Some(TargetMachineCallable::Machine(registrar));
    published.interfaces.callback_applications.clear();
    published.interfaces.calling_abi_signatures.clear();
    published.machines[0].blocks[0].operations.clear();
    assert!(admits_published_policy_entry(&published, root));
    assert!(!admits_published_policy_entry(&published, leaf));
    assert!(!admits_published_policy_entry(&published, registrar));
    assert!(!admits_published_policy_entry(&module, root));
    let mut operation = module.machines[2].blocks[0].operations[0].clone();
    operation.kind = OperationKind::RegisterAccess {
        service: None,
        event: terminal_psi::RegisterAccessEvent::CpuPause,
    };
    published.machines[3].blocks[0].operations = vec![operation].into();
    assert!(admit_psi_publication(&published).is_ok());
    assert!(!admits_published_policy_entry(&published, root));

    // Raw access can be a pending declaration even without a callback.
    // Only the disjoint policy closure may run during package review.
    let mut raw = module.clone();
    raw.interfaces.callback_applications.clear();
    raw.machines[0].blocks[0].operations[0].kind = OperationKind::BorrowAt {
        address: semantic_vocabulary::ValueId::new(1).unwrap(),
        element_count: None,
    };
    assert_eq!(package_policies(&raw).unwrap(), vec![root]);
    assert_eq!(
        first_unreviewed_publication_row(&raw, Some(TargetMachineCallable::Machine(root))),
        Some((registrar.get(), 77))
    );
    raw.machines[2].blocks[0].operations[0].kind = direct(registrar);
    assert!(package_policies(&raw).is_err());

    assert_eq!(package_policies(&module).unwrap(), vec![root]);
    assert_eq!(
        first_unreviewed_row(&module, Some(TargetMachineCallable::Machine(root))),
        Some((0, 152))
    );
    let mut operation = module.machines[2].blocks[0].operations[0].clone();
    for target in [callback, registrar, MachineId::new(99).unwrap()] {
        operation.kind = direct(target);
        module.machines[3].blocks[0].operations = vec![operation.clone()].into();
        assert!(package_policies(&module).is_err());
    }
    operation.kind = OperationKind::EstablishPrimitiveLocal {
        value: semantic_vocabulary::ValueId::new(1).unwrap(),
        range_obligation: None,
    };
    module.machines[3].blocks[0].operations = vec![operation.clone()].into();
    assert_eq!(package_policies(&module).unwrap(), vec![root]);
    operation.kind = OperationKind::WriteOnlyPrimitiveStore {
        destination: semantic_vocabulary::PlaceId::new(1).unwrap(),
        path: Vec::new(),
        value: semantic_vocabulary::ValueId::new(1).unwrap(),
        range_obligation: None,
    };
    module.machines[3].blocks[0].operations = vec![operation.clone()].into();
    assert_eq!(package_policies(&module).unwrap(), vec![root]);
    operation.kind = OperationKind::StructuralCaseMembership {
        source: semantic_vocabulary::PlaceId::new(1).unwrap(),
        path: Vec::new(),
        case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
    };
    module.machines[3].blocks[0].operations = vec![operation.clone()].into();
    assert_eq!(package_policies(&module).unwrap(), vec![root]);
    operation.kind = OperationKind::RegisterAccess {
        service: None,
        event: terminal_psi::RegisterAccessEvent::CpuPause,
    };
    module.machines[3].blocks[0].operations = vec![operation].into();
    assert!(package_policies(&module).is_err());
}

#[test]
fn reviewing_exact_registrations_never_admits_portable_psi_or_implicit_root() {
    let mut module = callback_inventory();
    let root = Some(TargetMachineCallable::Machine(module.machines[0].id));
    review_inventory(&module).unwrap();
    // Entryless inventory never gains an implicit root even with valid callbacks.
    assert_eq!(
        first_unreviewed_publication_row(&module, None),
        Some((0, 255))
    );
    for entry in [None, root] {
        module.entry = entry;
        assert!(
            admit_psi_publication(&module)
                .unwrap_err()
                .contains("tag 152")
        );
        assert_eq!(first_unreviewed_row(&module, root), Some((0, 152)));
        // Native preparation and native lowering admit checked async callbacks.
        assert!(admit_psi_preparation(&module).is_ok());
        assert_eq!(first_unreviewed_publication_row(&module, root), None);
    }
    assert!(review_inventory(&module).is_err());

    // Negative twin: any tampered callback registration must be refused
    // across preparation and native lowering as well as publication.
    let mut tampered = callback_inventory();
    tampered.entry = root;
    tampered.interfaces.callback_applications[0].entry_admitted = false;
    assert!(
        admit_psi_preparation(&tampered)
            .unwrap_err()
            .contains("tag 152")
    );
    assert_eq!(
        first_unreviewed_publication_row(&tampered, root),
        Some((0, 152))
    );

    let mut synchronous = callback_inventory();
    synchronous.entry = root;
    synchronous.interfaces.calling_abi_signatures[0]
        .storage
        .as_mut()
        .unwrap()
        .telescope
        .binders[0]
        .invokes_synchronously = true;
    assert!(
        admit_psi_preparation(&synchronous)
            .unwrap_err()
            .contains("tag 152")
    );
    assert_eq!(
        first_unreviewed_publication_row(&synchronous, root),
        Some((0, 152))
    );
}

#[test]
fn review_checks_both_sides_of_the_registrar_binding() {
    let original = callback_inventory();
    let reject = |change: fn(&mut terminal_psi::TerminalCallbackApplication)| {
        let mut module = original.clone();
        change(&mut module.interfaces.callback_applications[0]);
        assert!(review_inventory(&module).unwrap_err().contains("tag 152"));
    };
    reject(|application| {
        application.registrar_machine = semantic_vocabulary::MachineId::new(2).unwrap()
    });
    reject(|application| application.registrar = semantic_vocabulary::OperationId::new(2).unwrap());
    reject(|application| application.static_machine_ordinal += 1);
    reject(|application| application.requirement = format!("{}x", application.requirement).into());
    reject(|application| {
        application.calling_owner_application =
            format!("{}x", application.calling_owner_application).into()
    });
    reject(|application| application.entry_admitted = false);
    reject(|application| application.boundary = None);
    reject(|application| application.published_contract[0] ^= 1);
    reject(|application| application.body.contract[0] ^= 1);
    let mut module = original.clone();
    let mut duplicate = module.interfaces.callback_applications[0].clone();
    duplicate.application_index += 1;
    module.interfaces.callback_applications.push(duplicate);
    assert!(review_inventory(&module).is_err());
    module.interfaces.callback_applications.clear();
    assert!(review_inventory(&module).is_err());
    let root = Some(TargetMachineCallable::Machine(module.machines[0].id));
    assert_eq!(first_unreviewed_row(&module, root), Some((0, 152)));
    assert_eq!(
        first_unreviewed_publication_row(&module, root),
        Some((0, 152))
    );
    assert!(
        admit_psi_publication(&module)
            .unwrap_err()
            .contains("tag 152")
    );
    let mut module = original.clone();
    module.interfaces.provider_candidates.clear();
    assert!(review_inventory(&module).is_err());
    let mut module = original;
    module.interfaces.calling_abi_signatures[0]
        .storage
        .as_mut()
        .unwrap()
        .telescope
        .binders[0]
        .invokes_synchronously = true;
    assert!(review_inventory(&module).is_err());
}

#[test]
fn callback_metadata_never_grants_execution_or_an_implicit_root() {
    let bytes = include_bytes!(
        "../../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    let mut module = artifact.semantic_module().clone();
    let machine = &module.machines[0];
    let root = Some(TargetMachineCallable::Machine(machine.id));
    let application = terminal_psi::TerminalCallbackApplication {
        application_index: 0,
        registrar_machine: machine.id,
        registrar: semantic_vocabulary::OperationId::new(1).unwrap(),
        static_machine_ordinal: 0,
        requirement: "Missing::entry".into(),
        calling_owner_application: "Missing".into(),
        boundary: None,
        published_contract: [1; 32],
        entry_admitted: true,
        body: machine.declaration.clone().unwrap(),
    };
    module.interfaces.callback_applications.push(application);
    for entry in [root, None] {
        module.entry = entry;
        assert!(
            admit_psi_publication(&module)
                .unwrap_err()
                .contains("tag 152")
        );
        assert_eq!(first_unreviewed_row(&module, root), Some((0, 152)));
        assert_eq!(
            first_unreviewed_publication_row(&module, root),
            Some((0, 152))
        );
    }
}

#[test]
fn an_optional_suspension_needs_no_plan_until_a_call_can_suspend() {
    let bytes = include_bytes!(
        "../../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    // Isolate one returning body from the fixture's external dispatch.
    let mut module = TerminalModule::declarations();
    let mut leaf = artifact.semantic_module().machines[0].clone();
    let leaf_id = leaf.id;
    leaf.published_may_suspend = true;
    leaf.blocks = vec![terminal_psi::Block::plain(
        leaf.entry,
        vec![],
        Terminator::ReturnUnit {
            edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            cleanup_actions: vec![].into(),
        },
    )]
    .into();
    module.machines.push(leaf);
    module.entry = Some(TargetMachineCallable::Machine(leaf_id));
    assert_eq!(first_unreviewed_row(&module, module.entry), None);
    module.machines[0].declared_must_suspend = true;
    assert_eq!(
        first_unreviewed_row(&module, module.entry),
        Some((leaf_id.get(), 121))
    );
    module.machines[0].declared_must_suspend = false;
    module.machines[0].blocks[0]
        .operations
        .push(terminal_psi::Operation::unsuspended(
            semantic_vocabulary::OperationId::new(999).unwrap(),
            terminal_psi::OperationResult::Unit,
            OperationKind::CallUnit {
                callee: leaf_id,
                arguments: vec![].into(),
                erased_arguments: vec![].into(),
                erased_proof_arguments: vec![].into(),
                structural_arguments: vec![].into(),
                claim_transfers: vec![].into(),
                requirement_obligations: vec![].into(),
                crash_continuations: vec![].into(),
            },
        ));
    assert_eq!(
        first_unreviewed_row(&module, module.entry),
        Some((leaf_id.get(), 121))
    );
    assert!(admit_psi_publication(&module).is_err());
}

#[test]
fn publication_checks_all_rows_even_without_a_default_entry() {
    let check_publication = |module: &TerminalModule| {
        let direct = admit_psi_publication(module);
        assert_eq!(
            ClosedSynchronization::inspect(module).admit_publication(),
            direct
        );
        direct
    };
    assert!(check_publication(&TerminalModule::declarations()).is_err());
    let bytes = include_bytes!(
        "../../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    let mut module = artifact.semantic_module().clone();
    check_publication(&module).unwrap();
    module.entry = None;
    check_publication(&module).unwrap();
    module.execution.suspension_call_plan_count = 1;
    assert!(check_publication(&module).unwrap_err().contains("tag 121"));
    module.execution.suspension_call_plan_count = 0;
    module.machines.last_mut().unwrap().blocks.clear();
    assert!(check_publication(&module).unwrap_err().contains("tag 255"));
}

#[test]
fn declaration_only_package_review_admits_empty_machines_but_checks_global_obligations() {
    let declarations = TerminalModule::declarations();
    assert_eq!(package_policies(&declarations).unwrap(), Vec::new());
    // Declaration-only package review must never admit executable publication or dispatch.
    assert!(
        admit_psi_publication(&declarations)
            .unwrap_err()
            .contains("tag 255")
    );
    assert_eq!(first_unreviewed_row(&declarations, None), Some((0, 255)));
    assert_eq!(
        first_unreviewed_publication_row(&declarations, None),
        Some((0, 255))
    );

    // Fail-closed negative twins: global obligations on a zero-machine inventory are refused.
    let mut with_suspension = declarations.clone();
    with_suspension.execution.suspension_call_plan_count = 1;
    assert!(
        review_inventory(&with_suspension)
            .unwrap_err()
            .contains("tag 121")
    );

    let bytes = include_bytes!(
        "../../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    let fixture_machine = &artifact.semantic_module().machines[0];

    let mut with_dangling_callback = declarations.clone();
    with_dangling_callback
        .interfaces
        .callback_applications
        .push(terminal_psi::TerminalCallbackApplication {
            application_index: 0,
            registrar_machine: fixture_machine.id,
            registrar: semantic_vocabulary::OperationId::new(1).unwrap(),
            static_machine_ordinal: 0,
            requirement: "Missing::entry".into(),
            calling_owner_application: "Missing".into(),
            boundary: None,
            published_contract: [1; 32],
            entry_admitted: true,
            body: fixture_machine.declaration.clone().unwrap(),
        });
    assert!(
        review_inventory(&with_dangling_callback)
            .unwrap_err()
            .contains("tag 152")
    );

    let mut with_entry = declarations.clone();
    with_entry.entry = Some(TargetMachineCallable::Machine(
        semantic_vocabulary::MachineId::new(1).unwrap(),
    ));
    assert!(review_inventory(&with_entry).is_err());

    // Non-empty module with an empty-block machine must still be refused with tag 255.
    let mut empty_block = artifact.semantic_module().clone();
    empty_block.entry = None;
    empty_block.machines.last_mut().unwrap().blocks.clear();
    assert!(
        review_inventory(&empty_block)
            .unwrap_err()
            .contains("tag 255")
    );
}

#[test]
fn dormant_portable_provider_calls_requires_unreachable_bijection_and_entry() {
    let bytes = include_bytes!(
        "../../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    let mut module = TerminalModule::declarations();
    let mut live = artifact.semantic_module().machines[0].clone();
    let live_id = semantic_vocabulary::MachineId::new(1).unwrap();
    live.id = live_id;
    live.published_may_suspend = false;
    live.declared_must_block = false;
    live.declared_must_suspend = false;
    live.blocks = vec![terminal_psi::Block::plain(
        live.entry,
        vec![],
        Terminator::ReturnUnit {
            edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            cleanup_actions: vec![].into(),
        },
    )]
    .into();
    let mut dormant = live.clone();
    let dormant_id = semantic_vocabulary::MachineId::new(2).unwrap();
    dormant.id = dormant_id;
    dormant.published_may_suspend = true;
    module.machines = vec![live, dormant];
    module.entry = Some(TargetMachineCallable::Machine(live_id));

    // No root cannot authorize dormant suspension crossings.
    assert!(!dormant_portable_provider_calls(&module, None));
    // Unreachable suspending body with empty crossings still fails `portable_provider_calls`.
    assert!(!dormant_portable_provider_calls(&module, module.entry));

    // Tampering with plan counts without matching sites/crossings must fail closed.
    module.execution.suspension_call_plan_count = 1;
    assert!(!dormant_portable_provider_calls(&module, module.entry));
    assert_eq!(
        first_unreviewed_publication_row(&module, module.entry),
        Some((0, 121))
    );
    assert_eq!(first_unreviewed_row(&module, module.entry), Some((0, 121)));
    module.execution.suspension_call_plan_count = 0;

    // Live body marked `published_may_suspend` must fail closed.
    module.machines[0].published_may_suspend = true;
    assert!(!dormant_portable_provider_calls(&module, module.entry));
    module.machines[0].published_may_suspend = false;

    // Calling the dormant machine from the entry must fail closed.
    module.machines[0].blocks[0]
        .operations
        .push(terminal_psi::Operation::unsuspended(
            semantic_vocabulary::OperationId::new(999).unwrap(),
            terminal_psi::OperationResult::Unit,
            OperationKind::CallUnit {
                callee: dormant_id,
                arguments: vec![].into(),
                erased_arguments: vec![].into(),
                erased_proof_arguments: vec![].into(),
                structural_arguments: vec![].into(),
                claim_transfers: vec![].into(),
                requirement_obligations: vec![].into(),
                crash_continuations: vec![].into(),
            },
        ));
    assert!(!dormant_portable_provider_calls(&module, module.entry));

    // `declared_must_suspend` anywhere fails closed even when unreachable.
    module.machines[0].blocks[0].operations.clear();
    module.machines[1].declared_must_suspend = true;
    assert!(!dormant_portable_provider_calls(&module, module.entry));
}

#[test]
fn closed_synchronization_admit_publication_matches_admit_psi_publication() {
    let bytes = include_bytes!(
        "../../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    let closed = artifact.closed_module();
    let module = closed.module();
    let summary = ClosedSynchronization::inspect(module);
    assert_eq!(
        summary.admit_publication().is_ok(),
        admit_psi_publication(module).is_ok()
    );
    assert_eq!(
        closed.admit_psi_preparation().is_ok(),
        admit_psi_publication(module).is_ok()
    );

    // Fail-closed twin: suspension plan mismatch must refuse publication.
    let mut tampered = module.clone();
    tampered.execution.suspension_call_plan_count = 1;
    let tampered_summary = ClosedSynchronization::inspect(&tampered);
    assert!(tampered_summary.admit_publication().is_err());
    assert!(admit_psi_publication(&tampered).is_err());
}

#[test]
fn package_inventory_admits_open_callable_parameter_call_but_rejects_foreign_descriptor() {
    let bytes = include_bytes!(
        "../../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    let mut module = TerminalModule::declarations();
    let mut machine = artifact.semantic_module().machines[0].clone();
    let machine_id = semantic_vocabulary::MachineId::new(1).unwrap();
    machine.id = machine_id;
    machine.published_may_suspend = false;
    machine.declared_must_block = false;
    machine.declared_must_suspend = false;
    machine.blocks = vec![terminal_psi::Block::plain(
        machine.entry,
        vec![],
        Terminator::ReturnUnit {
            edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            cleanup_actions: vec![].into(),
        },
    )]
    .into();
    machine.blocks[0]
        .operations
        .push(terminal_psi::Operation::unsuspended(
            semantic_vocabulary::OperationId::new(1).unwrap(),
            terminal_psi::OperationResult::Unit,
            OperationKind::CallMachine {
                callee: semantic_vocabulary::ValueId::new(1).unwrap(),
                contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
                arguments: vec![].into(),
                erased_arguments: vec![].into(),
                erased_proof_arguments: vec![].into(),
                structural_arguments: vec![].into(),
                claim_transfers: vec![].into(),
                requirement_obligations: vec![].into(),
                crash_continuations: vec![].into(),
            },
        ));
    module.machines.push(machine);

    // Library package invoking a caller-supplied callable parameter with no local descriptors:
    // package inventory review admits it, while closed executable publication still refuses tag 111.
    assert!(review_inventory(&module).is_ok());
    let mut closed_exec = module.clone();
    closed_exec.entry = Some(TargetMachineCallable::Machine(machine_id));
    assert!(
        admit_psi_publication(&closed_exec)
            .unwrap_err()
            .contains("tag 111")
    );
    assert_eq!(
        first_unreviewed_row(&closed_exec, closed_exec.entry),
        Some((machine_id.get(), 111))
    );

    // Fail-closed negative twin: a non-empty descriptor catalog pointing to a missing/foreign
    // machine ID must still be refused by package inventory review with tag 111.
    let mut foreign = module.clone();
    foreign
        .execution
        .callables
        .descriptors
        .push(terminal_psi::TerminalMachineDescriptor {
            id: semantic_vocabulary::MachineDescriptorId::new(1).unwrap(),
            contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
            machine: semantic_vocabulary::MachineId::new(999).unwrap(),
            origin: terminal_psi::TerminalMachineDescriptorOrigin {
                application: terminal_psi::TerminalIdentityIndex(1),
                conformance: None,
                requirement: None,
            },
            refinement_obligations: vec![],
            refinement_evidence: vec![],
        });
    assert!(review_inventory(&foreign).unwrap_err().contains("tag 111"));
}
