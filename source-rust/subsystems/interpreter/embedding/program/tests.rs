use super::*;

#[cfg(test)]
mod assembly_return_tests {
    use super::*;
    use crate::boundary::effects::TerminalRuntimeSupplyRequest;
    use crate::engine::calls::frames::tests::empty_program;
    use semantic_vocabulary::{
        EdgeId, IntegerSign, IntegerType, IntegerValue, OperationId, ScalarType, ValueId,
    };
    use terminal_psi::{
        AsmRegisterView, AssemblyExitConstraint, Operation, OperationKind, OperationResult,
        TerminalMachineResult, Terminator, ValueDeclaration,
    };

    fn artifact(register: &str) -> terminal_codec::CanonicalTerminalArtifact {
        let mut module = (**empty_program().catalogs).clone();
        let body = &mut module.machines[0];
        let (slot, _, _) = language_core::inline_assembly::scratch_register(register).unwrap();
        let returned = AsmRegisterView::from_scratch_slot(slot).unwrap();
        let value = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()),
            qualifications: Default::default(),
        };
        body.contract.result = TerminalMachineResult::Scalar(value);
        body.assembly_target_requirement = returned.target();
        body.blocks[0].operations = vec![Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(value),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(42),
            },
        )];
        body.blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: value.id,
            cleanup_actions: Vec::new(),
        };
        body.blocks[0].assembly_exit = Some(AssemblyExitConstraint::ScalarReturn(returned));
        let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
        terminal_codec::CanonicalTerminalArtifact::from_parts(module, record, None).unwrap()
    }

    #[test]
    fn a_reached_register_return_requires_its_installed_result_placement() {
        for (name, correct, wrong) in [("linux_x86_64", "eax", "ecx"), ("macos_arm64", "w0", "w1")]
        {
            for (register, compatible) in [(correct, true), (wrong, false)] {
                let artifact = artifact(register);
                let program = TerminalProgram::borrow(artifact.view()).unwrap();
                assert!(matches!(
                    program.execution_requirements(None),
                    Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "assembly catalog target requirement is not established by the target environment"
                    ))
                ));
                let target = psi_target_layouts::terminal_target_context(artifact.view(), name);
                let supplies = program
                    .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
                        entry: None,
                        installation: None,
                        host_imports: &[],
                        external_completions: &[],
                        target_machines: Some(&target),
                        target_layouts: None,
                        native_code_layouts: None,
                        memory_ordering: None,
                        x86_flags: None,
                    })
                    .unwrap();
                let result = program.execution_requirements(Some(&supplies));
                if compatible {
                    result.unwrap();
                } else {
                    assert!(matches!(
                        result,
                        Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "authored assembly register does not hold this calling convention's scalar result"
                        ))
                    ));
                }
            }
        }
    }

    #[test]
    fn with_execution_context_reuses_admitted_program_and_supplies_for_entry_validates() {
        let artifact = artifact("eax");
        let program = TerminalProgram::borrow(artifact.view()).unwrap();
        let target = psi_target_layouts::terminal_target_context(artifact.view(), "linux_x86_64");
        let facts = psi_target_layouts::LayoutTargetFacts {
            profile: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        };
        let layouts =
            psi_target_layouts::admit_target_layouts(artifact.view(), &target, &facts).unwrap();
        let supplies = program
            .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
                entry: None,
                installation: None,
                host_imports: &[],
                external_completions: &[],
                target_machines: Some(&target),
                target_layouts: Some(&layouts),
                native_code_layouts: None,
                memory_ordering: None,
                x86_flags: None,
            })
            .unwrap();
        let bound = program.with_execution_context(Some(&supplies), None);
        let reused = bound.execution_program(Some(&supplies), None);
        assert!(std::sync::Arc::ptr_eq(&bound.program, &reused));

        let entry_id = artifact.semantic_module().machines[0].id;
        let same_entry = bound.supplies_for_entry(&supplies, entry_id).unwrap();
        let reused_for_entry = bound.execution_program(Some(&same_entry), None);
        assert!(std::sync::Arc::ptr_eq(&bound.program, &reused_for_entry));

        let missing = MachineId::new(9999).unwrap();
        assert!(matches!(
            bound.supplies_for_entry(&supplies, missing),
            Err(TerminalInterpretError::VerifiedEntryMachineMissing)
        ));
    }
}

#[cfg(test)]
mod host_trust_tests {
    use super::*;

    #[test]
    fn received_artifacts_execute_only_with_host_trust_in_their_exact_bytes() {
        let mut module = TerminalModule::declarations();
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let declaration = identities.intern("envelope_owned_declaration");
        module.identities = identities.build();
        let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
        let identity = closed.identity();
        let record = terminal_codec::PsiOptimizationExecutionRecord::new(
            Default::default(),
            identity,
            identity,
        )
        .unwrap();
        let artifact =
            terminal_codec::CanonicalTerminalArtifact::from_closed_parts(closed, record, None)
                .unwrap();
        // The producer may reuse its own immutable output.
        assert!(TerminalProgram::borrow(artifact.view()).is_ok());
        assert!(TerminalProgram::retain(artifact.retain_code()).is_ok());

        // The same bytes received from outside the process stay
        // inspectable, but neither the decoded view nor retained code
        // executes without the host's decision.
        let received = std::sync::Arc::new(
            terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap(),
        );
        assert_eq!(received.view().identity(), identity);
        assert!(matches!(
            TerminalProgram::borrow(received.view()),
            Err(psi_authorization::ArtifactTrustError::ProducerTrustRequired)
        ));
        assert!(matches!(
            TerminalProgram::retain(received.retain_code()),
            Err(psi_authorization::ArtifactTrustError::ProducerTrustRequired)
        ));
        // Rebuilding the artifact from the received closed module keeps
        // the received marker: identity fields cannot launder it.
        let rebuilt = terminal_codec::CanonicalTerminalArtifact::from_closed_parts(
            received.closed_module().clone(),
            received.optimization().clone(),
            None,
        )
        .unwrap();
        assert!(TerminalProgram::borrow(rebuilt.view()).is_err());
        assert!(matches!(
            psi_authorization::authorize_terminal_artifact(std::sync::Arc::clone(&received), None),
            Err(psi_authorization::ArtifactTrustError::ProducerTrustRequired)
        ));

        let host = psi_authorization::HostProducerTrust::accept("embedding test host");
        let authorized =
            psi_authorization::authorize_terminal_artifact(received, Some(&host)).unwrap();
        let program = TerminalProgram::admit(&authorized);
        assert_eq!(program.terminal_psi(), identity);
        assert_eq!(program.closed_module().unwrap().identity(), identity);
        assert_eq!(
            program.module().identities.text(declaration),
            Some("envelope_owned_declaration")
        );
    }
}

#[cfg(test)]
mod prepared_membership_tests {
    use super::*;

    #[test]
    fn an_admitted_program_prepares_its_declaration_plans_once() {
        let bytes = std::fs::read(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        ))
        .unwrap();
        let received = std::sync::Arc::new(
            terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap(),
        );
        let host = psi_authorization::HostProducerTrust::accept("embedding test host");
        let authorized =
            psi_authorization::authorize_terminal_artifact(received, Some(&host)).unwrap();
        let program = TerminalProgram::admit(&authorized);
        let admitted = &program.program;
        let std::borrow::Cow::Borrowed(first) = admitted.intrinsic_memberships() else {
            panic!("an admitted program keeps the plan it prepared");
        };
        let std::borrow::Cow::Borrowed(second) = admitted.intrinsic_memberships() else {
            panic!("an admitted program keeps the plan it prepared");
        };
        assert!(std::ptr::eq(first, second));
        assert_eq!(
            first,
            &terminal_semantics::IntrinsicMemberships::prepare(
                admitted.structural_types().values(),
                admitted.catalogs.types.structural_domains.iter(),
            )
        );
        let std::borrow::Cow::Borrowed(roster) = admitted.claim_roster().unwrap() else {
            panic!("an admitted program keeps the claim roster it prepared");
        };
        let std::borrow::Cow::Borrowed(again) = admitted.claim_roster().unwrap() else {
            panic!("an admitted program keeps the claim roster it prepared");
        };
        assert!(std::ptr::eq(roster, again));
        assert_eq!(
            Ok(roster),
            terminal_semantics::owned_structure::ClaimRoster::prepare(
                admitted.structural_types().values()
            )
            .as_ref()
        );
        // An execution with no other layout or geometry reuses the same
        // prepared program rather than preparing again.
        assert!(std::sync::Arc::ptr_eq(
            &program.execution_program(None, None),
            &program.program
        ));
    }
}

#[cfg(test)]
mod instance_containment_tests {
    use super::*;
    use crate::{TerminalExecutionStatus, TerminalInstanceCloseError, TerminalInstanceError};

    fn instantiate<'artifact>(
        authorized: &'artifact psi_authorization::AuthorizedTerminalArtifact,
    ) -> TerminalInstance<'static, 'artifact> {
        TerminalProgram::admit(authorized)
            .instantiate(TerminalInstantiation {
                float_evaluation: Default::default(),
                scalar_arguments: &[],
                structural_inputs: Default::default(),
                installation: None,
                account: None,
                entry_results: None,
                scalar_application: None,
                scalar_admission: None,
            })
            .unwrap()
    }

    #[test]
    fn a_separate_local_entry_cannot_reach_an_unreviewed_program() {
        use super::execution::isolated_local_entry;
        use crate::engine::calls::frames::tests::empty_program;
        use semantic_vocabulary::OperationId;
        use terminal_psi::{Operation, OperationKind, OperationResult};

        let mut module = (**empty_program().catalogs).clone();
        let main = module.machines[0].id;
        let policy = MachineId::new(2).unwrap();
        let mut helper = module.machines[0].clone();
        helper.id = policy;
        module.machines.push(helper);
        let op = |kind| {
            Operation::unsuspended(OperationId::new(1).unwrap(), OperationResult::Unit, kind)
        };
        module.machines[0].blocks[0]
            .operations
            .push(op(OperationKind::AtomicFence {
                ordering: language_core::atomic::FenceOrdering::ReceivePublish,
            }));
        assert!(isolated_local_entry(&module, policy));
        assert!(!isolated_local_entry(&module, main));
        assert!(!isolated_local_entry(&module, MachineId::new(3).unwrap()));
        module.execution.suspension_call_plan_count = 1;
        assert!(!isolated_local_entry(&module, policy));
        module.execution.suspension_call_plan_count = 0;
        let call = |callee| {
            op(OperationKind::CallUnit {
                callee,
                arguments: vec![],
                erased_arguments: vec![],
                erased_proof_arguments: vec![],
                structural_arguments: vec![],
                claim_transfers: vec![],
                requirement_obligations: vec![],
                crash_continuations: vec![],
            })
        };
        module.machines[1].blocks[0].operations.push(call(policy));
        assert!(isolated_local_entry(&module, policy));
        module.machines[1].blocks[0].operations[0] = call(main);
        assert!(!isolated_local_entry(&module, policy));
    }

    #[test]
    fn empty_dormant_body_cannot_start_while_ordinary_fences_execute() {
        use crate::engine::calls::frames::tests::empty_program;
        use semantic_vocabulary::OperationId;
        use terminal_psi::{Operation, OperationKind, OperationResult};

        // Negative: a structurally malformed dormant body (empty blocks -> tag
        // 255) is refused on direct execution and through an instance.
        let mut malformed_module = (**empty_program().catalogs).clone();
        let mut dormant = malformed_module.machines[0].clone();
        dormant.id = MachineId::new(2).unwrap();
        dormant.blocks.clear();
        malformed_module.machines.push(dormant);
        let malformed_record =
            terminal_codec::build_identity_optimization_execution_record(&malformed_module)
                .unwrap();
        let malformed_artifact = terminal_codec::CanonicalTerminalArtifact::from_parts(
            malformed_module,
            malformed_record,
            None,
        )
        .unwrap();
        let malformed_program = TerminalProgram::borrow(malformed_artifact.view()).unwrap();
        let start_result = malformed_program.start_execution(&[], Default::default(), None);
        assert!(
            matches!(
                start_result,
                Err(TerminalArtifactInterpretError::Execution(
                    TerminalInterpretError::UnsupportedSemanticVariant(
                        "unreviewed synchronization in executable Psi"
                    )
                ))
            ),
            "unexpected start_execution result: {:?}",
            start_result.err()
        );
        let host = psi_authorization::HostProducerTrust::accept("containment test host");
        let malformed_authorized = psi_authorization::authorize_terminal_artifact(
            std::sync::Arc::new(malformed_artifact),
            Some(&host),
        )
        .unwrap();
        let artifact_result = crate::TerminalExecution::start_artifact(
            &malformed_authorized,
            &[],
            Default::default(),
        );
        assert!(
            matches!(
                artifact_result,
                Err(TerminalArtifactInterpretError::Execution(
                    TerminalInterpretError::UnsupportedSemanticVariant(
                        "unreviewed synchronization in executable Psi"
                    )
                ))
            ),
            "unexpected start_artifact result: {:?}",
            artifact_result.err()
        );
        let mut malformed_instance = instantiate(&malformed_authorized);
        for _ in 0..2 {
            let invoke_result =
                malformed_instance.invoke(&mut terminal_work::WorkMeter::with_budget(1));
            assert!(
                matches!(
                    invoke_result,
                    Err(TerminalInstanceError::Execution(
                        TerminalInterpretError::UnsupportedSemanticVariant(
                            "unreviewed synchronization in executable Psi"
                        )
                    ))
                ),
                "unexpected invoke result: {invoke_result:?}"
            );
        }

        // Positive: an ordinary AtomicFence executes cleanly outside strict-serial
        // synchronization admission.
        let mut fence_module = (**empty_program().catalogs).clone();
        fence_module.machines[0].blocks[0]
            .operations
            .push(Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::AtomicFence {
                    ordering: language_core::atomic::FenceOrdering::ReceivePublish,
                },
            ));
        let fence_record =
            terminal_codec::build_identity_optimization_execution_record(&fence_module).unwrap();
        let fence_artifact =
            terminal_codec::CanonicalTerminalArtifact::from_parts(fence_module, fence_record, None)
                .unwrap();
        let fence_program = TerminalProgram::borrow(fence_artifact.view()).unwrap();
        assert!(
            fence_program
                .start_execution(&[], Default::default(), None)
                .is_ok()
        );
        let fence_authorized = psi_authorization::authorize_terminal_artifact(
            std::sync::Arc::new(
                terminal_codec::CanonicalTerminalArtifact::from_bytes(&fence_artifact.to_bytes())
                    .unwrap(),
            ),
            Some(&host),
        )
        .unwrap();
        assert!(
            crate::TerminalExecution::start_artifact(&fence_authorized, &[], Default::default())
                .is_ok()
        );
        let mut fence_instance = instantiate(&fence_authorized);
        assert!(matches!(
            fence_instance.invoke(&mut terminal_work::WorkMeter::unbounded()),
            Ok(TerminalExecutionStatus::Complete(_))
        ));
    }

    // A work-budget pause keeps the activation and its custody: the
    // instance cannot be closed out from under it, and resuming
    // continues it rather than starting over. Once it settles, closing
    // ends every entry, observation and binding.
    #[test]
    fn a_paused_instance_keeps_its_activation_until_it_settles() {
        let bytes = std::fs::read(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        ))
        .unwrap();
        let received = std::sync::Arc::new(
            terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap(),
        );
        let host = psi_authorization::HostProducerTrust::accept("containment test host");
        let authorized =
            psi_authorization::authorize_terminal_artifact(received, Some(&host)).unwrap();

        let mut instance = instantiate(&authorized);
        assert!(matches!(
            instance.invoke(&mut terminal_work::WorkMeter::with_budget(1)),
            Ok(TerminalExecutionStatus::SponsorExhausted(_))
        ));
        assert!(!instance.is_finished());
        assert_eq!(instance.close(), Err(TerminalInstanceCloseError::Busy));
        assert!(!instance.is_closed());
        assert!(matches!(
            instance.invoke(&mut terminal_work::WorkMeter::unbounded()),
            Ok(TerminalExecutionStatus::Complete(_))
        ));
        assert!(instance.is_finished());

        assert_eq!(instance.close(), Ok(()));
        assert!(instance.is_closed());
        assert!(matches!(
            instance.invoke(&mut terminal_work::WorkMeter::unbounded()),
            Err(TerminalInstanceError::Closed)
        ));
        assert!(matches!(
            instance.observe_private_entry_ram(),
            Err(TerminalInstanceError::Closed)
        ));
        assert!(instance.take_returned_provider_storage(&[]).is_err());
        assert!(instance.effects().is_empty());

        // A fresh instance of the same program is independent: closing
        // the first left nothing it could reach.
        let mut fresh = instantiate(&authorized);
        assert!(matches!(
            fresh.invoke(&mut terminal_work::WorkMeter::unbounded()),
            Ok(TerminalExecutionStatus::Complete(_))
        ));
    }

    // A stopped guest with no provider operation outstanding has nothing
    // to settle: discarding it reclaims its activation at once, it never
    // resumes, and it closes.
    #[test]
    fn a_discarded_paused_instance_never_resumes() {
        let bytes = std::fs::read(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        ))
        .unwrap();
        let received = std::sync::Arc::new(
            terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap(),
        );
        let host = psi_authorization::HostProducerTrust::accept("containment test host");
        let authorized =
            psi_authorization::authorize_terminal_artifact(received, Some(&host)).unwrap();

        let mut instance = instantiate(&authorized);
        assert!(matches!(
            instance.invoke(&mut terminal_work::WorkMeter::with_budget(1)),
            Ok(TerminalExecutionStatus::SponsorExhausted(_))
        ));
        assert_eq!(instance.discard(), crate::TerminalDiscardStatus::Settled);
        assert!(!instance.is_closed());
        assert!(matches!(
            instance.invoke(&mut terminal_work::WorkMeter::unbounded()),
            Err(TerminalInstanceError::Discarded)
        ));
        assert!(instance.observe_private_entry_ram().is_err());
        assert!(instance.result().is_none());
        assert_eq!(instance.close(), Ok(()));
        assert!(instance.is_closed());

        // Discarding an instance that never ran just closes it.
        let mut unopened = instantiate(&authorized);
        assert_eq!(unopened.discard(), crate::TerminalDiscardStatus::Settled);
        assert!(unopened.is_closed());
    }
}

#[cfg(test)]
mod private_entry_target_tests {
    use super::*;

    #[test]
    #[ignore = "explicit qualification consumes OMEGA_ENTRY_RAM_CANONICAL_ARTIFACT"]
    fn private_entry_recipe_requires_exact_installed_geometry() {
        let path = std::env::var_os("OMEGA_ENTRY_RAM_CANONICAL_ARTIFACT")
            .expect("qualification must supply actual public CLI canonical output");
        let bytes = std::fs::read(path).expect("read actual canonical bytes");
        let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
            .expect("independent canonical admission");
        let host = psi_authorization::HostProducerTrust::accept("qualification host");
        let artifact = psi_authorization::authorize_terminal_artifact(
            std::sync::Arc::new(artifact),
            Some(&host),
        )
        .unwrap();
        let program = TerminalProgram::admit(&artifact);
        let artifact = artifact.artifact();
        let Some(terminal_psi::TargetMachineCallable::Machine(entry)) =
            artifact.semantic_module().entry
        else {
            panic!("ordinary direct entry required")
        };
        let row = artifact
            .semantic_module()
            .access
            .access_view_inputs
            .iter()
            .find(|row| row.machine == entry)
            .expect("actual direct placed row")
            .clone();
        let machines = psi_target_layouts::terminal_target_context(artifact.view(), "linux_x86_64");
        let layouts = psi_target_layouts::admit_target_layouts(
            artifact.view(),
            &machines,
            &psi_target_layouts::LayoutTargetFacts {
                profile: "linux_x86_64".into(),
                pointer_size: 8,
                pointer_alignment: 8,
                case_tag_size: 4,
                case_tag_alignment: 4,
                little_endian: true,
            },
        )
        .unwrap();
        let recipe = psi_entry_memory::admit_private_entry_ram(
            artifact.view(),
            &layouts,
            entry,
            &psi_entry_memory::PrivateEntryRamRecipe {
                input: row,
                contents: vec![41, 0, 0, 0, 3, 0, 0, 0],
            },
        )
        .expect("actual checked Linux typed initializer");
        let recipes = std::slice::from_ref(&recipe);
        assert!(
            program
                .execution_requirements_with_private_entry_ram(None, recipes)
                .is_err()
        );
        {
            let name = "macos_arm64";
            let other_machines = psi_target_layouts::terminal_target_context(artifact.view(), name);
            let other_layouts = psi_target_layouts::admit_target_layouts(
                artifact.view(),
                &other_machines,
                &psi_target_layouts::LayoutTargetFacts {
                    profile: name.into(),
                    pointer_size: 8,
                    pointer_alignment: 8,
                    case_tag_size: 4,
                    case_tag_alignment: 4,
                    little_endian: true,
                },
            )
            .unwrap();
            let installation = program
                .admit_runtime_supplies(crate::boundary::effects::TerminalRuntimeSupplyRequest {
                    native_code_layouts: None,
                    x86_flags: None,
                    memory_ordering: None,
                    entry: artifact.semantic_module().entry,
                    installation: None,
                    host_imports: &[],
                    external_completions: &[],
                    target_machines: Some(&other_machines),
                    target_layouts: Some(&other_layouts),
                })
                .expect("genuine admitted other-target installation");
            assert!(matches!(
            program.execution_requirements_with_private_entry_ram(Some(&installation), recipes),
            Err(crate::boundary::errors::TerminalInterpretError::TargetLayoutSelectionIdentityMismatch)
        ));
        }
    }

    #[test]
    fn isolated_local_auxiliary_entry_tolerates_unrelated_package_callbacks() {
        use crate::engine::calls::frames::tests::empty_program;
        use semantic_vocabulary::{MachineId, OperationId};
        use terminal_psi::{
            CheckedMachineDeclaration, NominalDeclarationIdentity, TerminalCallbackApplication,
            TerminalIdentityIndex,
        };

        let mut module = (**empty_program().catalogs).clone();
        let entry = module.machines[0].id;
        let unrelated_registrar = MachineId::new(entry.get() + 1).unwrap();
        let mut unrelated_body = module.machines[0].clone();
        unrelated_body.id = unrelated_registrar;
        module.machines.push(unrelated_body);
        // Auxiliary entry: distinct from the module's default entry.
        module.entry = None;
        let empty_identity = TerminalIdentityIndex(0);
        let empty_nominal = NominalDeclarationIdentity::new(empty_identity);
        module
            .interfaces
            .callback_applications
            .push(TerminalCallbackApplication {
                application_index: 0,
                registrar_machine: unrelated_registrar,
                registrar: OperationId::new(1).unwrap(),
                static_machine_ordinal: 0,
                requirement: "ThreadEntry::run".into(),
                calling_owner_application: "ThreadHost".into(),
                boundary: None,
                published_contract: [0; 32],
                entry_admitted: true,
                body: CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: empty_nominal.clone(),
                    state: empty_nominal,
                    semantic_declaration: empty_identity,
                    parameter_types: Vec::new(),
                    callable: empty_identity,
                    result_type: empty_identity,
                    contract: [0; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
            });
        // Positive: pure-local auxiliary entry does not reach the callback registrar.
        assert!(super::execution::isolated_local_entry(&module, entry));

        // Negative: default module entry is never admitted as an auxiliary entry.
        module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
        assert!(!super::execution::isolated_local_entry(&module, entry));
        module.entry = None;

        // Negative: another unreviewed global row still causes refusal.
        module.execution.suspension_call_plan_count = 1;
        assert!(!super::execution::isolated_local_entry(&module, entry));
        module.execution.suspension_call_plan_count = 0;

        // Negative: a callback naming an absent registrar machine fails closed.
        module.interfaces.callback_applications[0].registrar_machine =
            MachineId::new(entry.get() + 99).unwrap();
        assert!(!super::execution::isolated_local_entry(&module, entry));

        // Negative: if the auxiliary entry's own closure owns the callback registrar, refuse it.
        module.interfaces.callback_applications[0].registrar_machine = entry;
        assert!(!super::execution::isolated_local_entry(&module, entry));
    }
}
