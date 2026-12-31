// Unit tests for `TerminalProgram` admission, host trust, once-only caches, containment, and private entry RAM.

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
            secrecy: Default::default(),
        };
        body.contract.result = TerminalMachineResult::Scalar(value);
        body.assembly_target_requirement = returned.target();
        body.blocks[0].operations = vec![Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(value),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(42),
            },
        )]
        .into();
        body.blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: value.id,
            cleanup_actions: Vec::new().into(),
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
                    program.execution_requirements(Default::default()),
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
                let result = program.execution_requirements(
                    crate::TerminalExecutionRequirementsRequest::installed(&supplies),
                );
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
    fn checked_installation_is_reused_but_removing_its_target_is_refused() {
        let artifact = artifact("eax");
        let program = TerminalProgram::borrow(artifact.view()).unwrap();
        let target = psi_target_layouts::terminal_target_context(artifact.view(), "linux_x86_64");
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
        let mut paths = crate::TerminalImportPaths::default();
        program
            .execution_requirements(crate::TerminalExecutionRequirementsRequest {
                installation: Some(&supplies),
                import_paths: Some(&mut paths),
                ..Default::default()
            })
            .unwrap();
        let checked = program.program.checked_requirements.get().unwrap();
        assert_eq!(checked.0.as_ref(), Some(&supplies));
        let execute = |installation: &TerminalRuntimeSupplies| {
            let mut instance = program
                .instantiate(TerminalInstantiation {
                    installation: Some(installation),
                    ..Default::default()
                })
                .unwrap();
            let crate::TerminalExecutionStatus::Complete(result) = instance
                .invoke(&mut terminal_work::WorkMeter::unbounded())
                .unwrap()
            else {
                panic!("expected the register return")
            };
            result
        };
        assert_eq!(execute(&supplies), execute(&supplies.clone()));
        assert!(std::ptr::eq(
            checked,
            program.program.checked_requirements.get().unwrap()
        ));

        let mut changed = supplies.clone();
        changed.target_machines = None;
        assert!(matches!(
            program.instantiate(TerminalInstantiation {
                installation: Some(&changed),
                ..Default::default()
            }),
            Err(TerminalArtifactInterpretError::Execution(
                TerminalInterpretError::UnsupportedSemanticVariant(
                    "assembly catalog target requirement is not established by the target environment"
                )
            ))
        ));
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

    fn assert_raw_refusal(module: TerminalModule) -> terminal_codec::CanonicalTerminalArtifact {
        let optimization =
            terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
        let artifact =
            terminal_codec::CanonicalTerminalArtifact::from_parts(module, optimization, None)
                .unwrap();
        let program = TerminalProgram::borrow(artifact.view()).unwrap();
        let unreviewed = TerminalInterpretError::UnsupportedSemanticVariant(
            "unreviewed synchronization in executable Psi",
        );
        let start = program.start_execution(&[], Default::default(), None);
        assert!(matches!(
            start,
            Err(TerminalArtifactInterpretError::Execution(error)) if error == unreviewed
        ));

        artifact
    }

    fn assert_unreviewed_module(module: TerminalModule) {
        let artifact = assert_raw_refusal(module);
        let unreviewed = TerminalInterpretError::UnsupportedSemanticVariant(
            "unreviewed synchronization in executable Psi",
        );
        // Authorizing the actual serialized artifact cannot skip admission.
        let host = psi_authorization::HostProducerTrust::accept("containment test host");
        let authorized = psi_authorization::authorize_terminal_artifact(
            std::sync::Arc::new(
                terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes())
                    .unwrap(),
            ),
            Some(&host),
        )
        .unwrap();
        let start = crate::CertifiedPsi::start_artifact(&authorized, &[], Default::default());
        assert!(matches!(
            start,
            Err(TerminalArtifactInterpretError::Execution(error)) if error == unreviewed
        ));
        let mut instance = instantiate(&authorized);
        for mut meter in [
            terminal_work::WorkMeter::with_budget(1),
            terminal_work::WorkMeter::unbounded(),
        ] {
            assert!(matches!(
                instance.invoke(&mut meter),
                Err(TerminalInstanceError::Execution(error)) if error == unreviewed
            ));
            assert_eq!(meter.usage().total_units(), 0);
            assert!(instance.effects().is_empty());
        }
    }

    #[test]
    fn unreviewed_synchronization_cannot_start_or_retry() {
        use crate::engine::calls::frames::tests::empty_program;
        use semantic_vocabulary::OperationId;
        use terminal_psi::{Operation, OperationKind, OperationResult};

        let mut module = (**empty_program().catalogs).clone();
        let mut dormant = module.machines[0].clone();
        dormant.id = MachineId::new(2).unwrap();
        dormant.blocks.clear();
        module.machines.push(dormant);
        // An empty body has no activation target. Even a borrowed, in-memory
        // program must refuse it. Serialized input fails earlier during decode.
        let malformed = assert_raw_refusal(module);
        assert!(
            terminal_codec::CanonicalTerminalArtifact::from_bytes(&malformed.to_bytes()).is_err()
        );

        let mut module = (**empty_program().catalogs).clone();
        module.machines[0].blocks[0]
            .operations
            .push(Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::AtomicFence {
                    ordering: language_core::atomic::FenceOrdering::ReceivePublish,
                },
            ));
        assert_unreviewed_module(module.clone());

        // A pure second root must not hide an unreviewed dormant body.
        let entry = MachineId::new(2).unwrap();
        let mut auxiliary = module.machines[0].clone();
        auxiliary.id = entry;
        auxiliary.blocks[0].operations.clear();
        module.machines.push(auxiliary);
        module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
        assert_unreviewed_module(module);
    }

    #[test]
    fn certified_raw_runner_owns_the_same_frame_across_quanta() {
        struct NoEffects;
        impl crate::TerminalEffectHandler for NoEffects {
            fn handle_effect(
                &mut self,
                _: &crate::TerminalEffect,
                _: crate::TerminalEffectMemory<'_>,
            ) -> Result<crate::TerminalEffectResult, crate::TerminalEffectRejection> {
                panic!("closed program requested a host effect")
            }
        }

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

        let mut runner: crate::CertifiedPsi<'static> =
            crate::CertifiedPsi::start_artifact(&authorized, &[], Default::default()).unwrap();
        drop(authorized);
        assert!(matches!(
            runner.resume(
                &mut terminal_work::WorkMeter::with_budget(1),
                &mut NoEffects
            ),
            Ok(TerminalExecutionStatus::SponsorExhausted(_))
        ));
        assert!(matches!(
            runner.resume(&mut terminal_work::WorkMeter::unbounded(), &mut NoEffects),
            Ok(TerminalExecutionStatus::Complete(_))
        ));
        assert!(runner.effects().is_empty());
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
                .execution_requirements(crate::TerminalExecutionRequirementsRequest {
                    private_entry_ram: recipes,
                    ..Default::default()
                })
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
            program.execution_requirements(crate::TerminalExecutionRequirementsRequest {
                installation: Some(&installation),
                private_entry_ram: recipes,
                ..Default::default()
            }),
            Err(crate::boundary::errors::TerminalInterpretError::TargetLayoutSelectionIdentityMismatch)
        ));
        }
    }

    #[test]
    fn auxiliary_entry_cannot_ignore_unrelated_package_callbacks() {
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
        let root = Some(terminal_psi::TargetMachineCallable::Machine(entry));
        assert_eq!(
            terminal_codec::first_unreviewed_row(&module, root),
            Some((0, 152))
        );
        module.interfaces.callback_applications.clear();
        assert_eq!(terminal_codec::first_unreviewed_row(&module, root), None);
        module.execution.suspension_call_plan_count = 1;
        assert_eq!(
            terminal_codec::first_unreviewed_row(&module, root),
            Some((0, 121))
        );
    }
}

#[cfg(test)]
mod merged_structural_overlay_tests {
    use crate::engine::calls::frames::tests::{empty_program, publish_fixture};
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, StructuralMultiplicity, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    fn make_type(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
        }
    }

    #[test]
    fn with_context_materializes_one_frozen_merged_structural_slice() {
        let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let mut fixture = empty_program();
        {
            let module = std::sync::Arc::get_mut(&mut fixture)
                .unwrap()
                .fixture_module_mut();
            module.types.structural_types = vec![
                make_type(1, StructuralTypeShape::PrimitiveScalar(u8_scalar)),
                make_type(
                    2,
                    StructuralTypeShape::FixedArray {
                        element: StructuralTypeId::new(1).unwrap(),
                        length: ArrayExtent::Literal(4),
                    },
                ),
            ];
        }
        let published = publish_fixture(&fixture);
        let base_program = &published.program;
        assert_eq!(
            base_program.structural_types().values().len(),
            2,
            "base module exposes both declarations"
        );

        let geometry: std::sync::Arc<[StructuralTypeDeclaration]> = vec![
            make_type(
                2,
                StructuralTypeShape::FixedArray {
                    element: StructuralTypeId::new(1).unwrap(),
                    length: ArrayExtent::Literal(16),
                },
            ),
            // Unmatched ID must never appear in the merged frozen slice.
            make_type(99, StructuralTypeShape::PrimitiveScalar(u32_scalar)),
        ]
        .into();

        let overlaid = base_program.with_context(None, Some(std::sync::Arc::clone(&geometry)));
        assert!(overlaid.matches_scalar_geometry(Some(&geometry)));
        assert!(!overlaid.matches_scalar_geometry(None));
        assert_eq!(overlaid.structural_types().values().len(), 2);
        assert!(
            overlaid
                .structural_types()
                .get(&StructuralTypeId::new(99).unwrap())
                .is_none()
        );
        assert_eq!(
            overlaid
                .structural_types()
                .scalar_array_leaf_shape(StructuralTypeId::new(2).unwrap()),
            Some((u8_scalar, 16))
        );
        // Base program remains untouched.
        assert_eq!(
            base_program
                .structural_types()
                .scalar_array_leaf_shape(StructuralTypeId::new(2).unwrap()),
            Some((u8_scalar, 4))
        );
    }
}

#[cfg(test)]
mod wave_body_slab_parity_tests {
    use super::*;
    use crate::boundary::effects::{
        TerminalEffect, TerminalEffectHandler, TerminalEffectRejection,
    };
    use crate::boundary::results::{TerminalExecutionResult, TerminalExecutionStatus};
    use crate::boundary::values::TerminalScalarValue;
    use crate::engine::calls::frames::tests::{empty_program, publish_fixture};
    use crate::engine::execution::TerminalExecution;
    use semantic_vocabulary::{
        BlockId, BooleanWidth, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId,
        ObligationId, OperationId, PlaceId, ScalarType, StructuralPlaceKind, StructuralTypeId,
        ValueId,
    };
    use terminal_psi::{
        Block, Operation, OperationKind, OperationResult, StructuralMultiplicity,
        StructuralOperationResult, StructuralPlaceDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape, SuccessorEdge, TerminalIdentityIndex, TerminalMachineResult,
        TerminalModule, Terminator, ValueDeclaration,
    };
    use terminal_work::WorkMeter;

    struct RejectingHandler;
    impl TerminalEffectHandler for RejectingHandler {
        fn handle_effect(
            &mut self,
            _: &TerminalEffect,
            _: crate::TerminalEffectMemory<'_>,
        ) -> Result<crate::TerminalEffectResult, TerminalEffectRejection> {
            unreachable!("pure parity test emits no effects")
        }
    }

    fn u64_ty() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
    }

    fn u64_decl(id: u64) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type: ScalarType::Integer(u64_ty()),
            qualifications: Default::default(),
            secrecy: Default::default(),
        }
    }

    fn bool_decl(id: u64) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type: ScalarType::BooleanBits(BooleanWidth::new(1).unwrap()),
            qualifications: Default::default(),
            secrecy: Default::default(),
        }
    }

    fn wrap_fixture(module: TerminalModule) -> std::sync::Arc<AdmittedTerminalProgram<'static>> {
        let identity = terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&module).unwrap(),
        );
        std::sync::Arc::new(AdmittedTerminalProgram::new(
            identity,
            std::sync::Arc::new(ProgramStorage::Fixture(module)),
            None,
            None,
        ))
    }

    fn pack_and_clear(module: &TerminalModule) -> TerminalModule {
        let mut packed = module.clone();
        packed.pack_wave_bodies_and_clear_blocks();
        assert!(
            !packed.wave_bodies.is_empty(),
            "wave_bodies must be populated after pack_wave_bodies_and_clear_blocks"
        );
        assert!(
            packed
                .machines
                .iter()
                .all(|machine| machine.blocks.is_empty()),
            "all machine.blocks must be empty after pack_wave_bodies_and_clear_blocks"
        );
        packed
    }

    fn run_to_completion(
        program: &std::sync::Arc<AdmittedTerminalProgram<'static>>,
    ) -> (Result<TerminalExecutionStatus, TerminalInterpretError>, u64) {
        let mut execution = TerminalExecution::start_with_program(
            std::sync::Arc::clone(program),
            &[],
            Default::default(),
            None,
            None,
        )
        .unwrap();
        let mut meter = WorkMeter::with_budget(10_000);
        let mut handler = RejectingHandler;
        let status = execution.resume(&mut meter, &mut handler);
        (status, meter.usage().total_units())
    }

    #[test]
    fn wave_body_slab_dominators_match_control_graph_dominators() {
        let mut module = (**empty_program().catalogs).clone();
        let cond = bool_decl(1);
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let b3 = BlockId::new(3).unwrap();
        let b4 = BlockId::new(4).unwrap();
        let b5 = BlockId::new(5).unwrap();
        let edge = |id, target| SuccessorEdge {
            edge: EdgeId::new(id).unwrap(),
            target,
            arguments: Default::default(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: Default::default(),
            cleanup_actions: Default::default(),
        };
        module.machines[0].entry = b1;
        module.machines[0].blocks = vec![
            Block {
                id: b1,
                parameters: Default::default(),
                erased_scalar_formals: Default::default(),
                erased_proof_formals: Default::default(),
                structural_parameters: Default::default(),
                operations: vec![Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(cond),
                    OperationKind::BooleanConstant { value: true },
                )]
                .into(),
                terminator: Terminator::Conditional {
                    condition: cond.id,
                    when_true: edge(1, b2).into(),
                    when_false: edge(2, b3).into(),
                },
                assembly_exit: None,
            },
            Block {
                id: b2,
                parameters: Default::default(),
                erased_scalar_formals: Default::default(),
                erased_proof_formals: Default::default(),
                structural_parameters: Default::default(),
                operations: Default::default(),
                terminator: Terminator::Jump {
                    edge: EdgeId::new(3).unwrap(),
                    target: b4,
                    arguments: Default::default(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    structural_arguments: Default::default(),
                    cleanup_actions: Default::default(),
                },
                assembly_exit: None,
            },
            Block {
                id: b3,
                parameters: Default::default(),
                erased_scalar_formals: Default::default(),
                erased_proof_formals: Default::default(),
                structural_parameters: Default::default(),
                operations: Default::default(),
                terminator: Terminator::Jump {
                    edge: EdgeId::new(4).unwrap(),
                    target: b4,
                    arguments: Default::default(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    structural_arguments: Default::default(),
                    cleanup_actions: Default::default(),
                },
                assembly_exit: None,
            },
            Block {
                id: b4,
                parameters: Default::default(),
                erased_scalar_formals: Default::default(),
                erased_proof_formals: Default::default(),
                structural_parameters: Default::default(),
                operations: Default::default(),
                terminator: Terminator::Conditional {
                    condition: cond.id,
                    when_true: edge(5, b2).into(),
                    when_false: edge(6, b5).into(),
                },
                assembly_exit: None,
            },
            Block {
                id: b5,
                parameters: Default::default(),
                erased_scalar_formals: Default::default(),
                erased_proof_formals: Default::default(),
                structural_parameters: Default::default(),
                operations: Default::default(),
                terminator: Terminator::ReturnUnit {
                    edge: EdgeId::new(7).unwrap(),
                    cleanup_actions: Default::default(),
                },
                assembly_exit: None,
            },
        ]
        .into();

        let expected_dom = terminal_semantics::control_graph::dominators(&module.machines[0]);
        let packed = pack_and_clear(&module);
        let body = body_view::machine_body_in_module(&packed, 0).unwrap();
        let slab_dom = body.dominators(packed.machines[0].entry);
        let block_ids = [b1, b2, b3, b4, b5];
        for (dom_slot, &dom_id) in block_ids.iter().enumerate() {
            for (target_slot, &target_id) in block_ids.iter().enumerate() {
                assert_eq!(
                    slab_dom.dominates_slots(dom_slot, target_slot),
                    expected_dom.dominates(dom_id, target_id),
                    "dominator mismatch for ({dom_id:?}, {target_id:?})"
                );
            }
        }
    }

    #[test]
    fn wave_body_slab_matches_blocks_on_multi_block_calls_and_primitives() {
        let mut module = (**empty_program().catalogs).clone();
        let prim_ty = StructuralTypeId::new(1).unwrap();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                id: prim_ty,
                identity: TerminalIdentityIndex(1),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(u64_ty())),
                scalar_restriction: None,
            });

        // Helper machine 2: adds 10 to its u64 argument via a primitive local round-trip.
        let callee_id = MachineId::new(2).unwrap();
        let mut callee = module.machines[0].clone();
        callee.id = callee_id;
        let arg = u64_decl(1);
        let ten = u64_decl(2);
        let added = u64_decl(3);
        let read_back = u64_decl(4);
        let local_place = PlaceId::new(1).unwrap();
        callee.contract.parameters = vec![arg];
        callee.contract.result = TerminalMachineResult::Scalar(read_back);
        callee.structural_places = vec![StructuralPlaceDeclaration {
            id: local_place,
            kind: StructuralPlaceKind::OperationResult {
                producer: OperationId::new(3).unwrap(),
                structural_type: prim_ty,
            },
        }]
        .into();
        callee.blocks = vec![Block {
            id: BlockId::new(1).unwrap(),
            parameters: Default::default(),
            erased_scalar_formals: Default::default(),
            erased_proof_formals: Default::default(),
            structural_parameters: Default::default(),
            operations: vec![
                Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(ten),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(10),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Scalar(added),
                    OperationKind::WrappingIntegerAdd {
                        left: arg.id,
                        right: ten.id,
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(3).unwrap(),
                    OperationResult::Structural(
                        StructuralOperationResult {
                            place: local_place,
                            structural_type: prim_ty,
                            multiplicity: StructuralMultiplicity::Unrestricted,
                            qualifications: Default::default(),
                            projected_qualifications: Default::default(),
                            additional_input_qualifications: Default::default(),
                            qualification_establishments: Default::default(),
                            claims: Default::default(),
                        }
                        .into(),
                    ),
                    OperationKind::EstablishPrimitiveLocal {
                        value: added.id,
                        range_obligation: None,
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(4).unwrap(),
                    OperationResult::Scalar(read_back),
                    OperationKind::PrimitiveScalarRead {
                        source: local_place,
                        path: Default::default(),
                    },
                ),
            ]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: read_back.id,
                cleanup_actions: Default::default(),
            },
            assembly_exit: None,
        }]
        .into();
        module.machines.push(callee);

        // Entry machine 1: loop summing 1..=5, then calling machine 2.
        let init_i = u64_decl(1);
        let init_acc = u64_decl(2);
        let loop_i = u64_decl(3);
        let loop_acc = u64_decl(4);
        let limit = u64_decl(5);
        let keep_going = bool_decl(6);
        let one = u64_decl(7);
        let next_i = u64_decl(8);
        let next_acc = u64_decl(9);
        let final_out = u64_decl(10);
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let b3 = BlockId::new(3).unwrap();
        let b4 = BlockId::new(4).unwrap();
        let main = &mut module.machines[0];
        main.contract.result = TerminalMachineResult::Scalar(final_out);
        main.blocks = vec![
            Block {
                id: b1,
                parameters: Default::default(),
                erased_scalar_formals: Default::default(),
                erased_proof_formals: Default::default(),
                structural_parameters: Default::default(),
                operations: vec![
                    Operation::unsuspended(
                        OperationId::new(1).unwrap(),
                        OperationResult::Scalar(init_i),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(1),
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(2).unwrap(),
                        OperationResult::Scalar(init_acc),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(0),
                        },
                    ),
                ]
                .into(),
                terminator: Terminator::Jump {
                    edge: EdgeId::new(1).unwrap(),
                    target: b2,
                    arguments: vec![init_i.id, init_acc.id].into(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    structural_arguments: Default::default(),
                    cleanup_actions: Default::default(),
                },
                assembly_exit: None,
            },
            Block {
                id: b2,
                parameters: vec![loop_i, loop_acc].into(),
                erased_scalar_formals: Default::default(),
                erased_proof_formals: Default::default(),
                structural_parameters: Default::default(),
                operations: vec![
                    Operation::unsuspended(
                        OperationId::new(3).unwrap(),
                        OperationResult::Scalar(limit),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(5),
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(4).unwrap(),
                        OperationResult::Scalar(keep_going),
                        OperationKind::IntegerLessOrEqual {
                            left: loop_i.id,
                            right: limit.id,
                        },
                    ),
                ]
                .into(),
                terminator: Terminator::Conditional {
                    condition: keep_going.id,
                    when_true: SuccessorEdge {
                        edge: EdgeId::new(2).unwrap(),
                        target: b3,
                        arguments: Default::default(),
                        erased_arguments: Default::default(),
                        erased_proof_arguments: Default::default(),
                        structural_arguments: Default::default(),
                        cleanup_actions: Default::default(),
                    }
                    .into(),
                    when_false: SuccessorEdge {
                        edge: EdgeId::new(3).unwrap(),
                        target: b4,
                        arguments: Default::default(),
                        erased_arguments: Default::default(),
                        erased_proof_arguments: Default::default(),
                        structural_arguments: Default::default(),
                        cleanup_actions: Default::default(),
                    }
                    .into(),
                },
                assembly_exit: None,
            },
            Block {
                id: b3,
                parameters: Default::default(),
                erased_scalar_formals: Default::default(),
                erased_proof_formals: Default::default(),
                structural_parameters: Default::default(),
                operations: vec![
                    Operation::unsuspended(
                        OperationId::new(5).unwrap(),
                        OperationResult::Scalar(one),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(1),
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(6).unwrap(),
                        OperationResult::Scalar(next_acc),
                        OperationKind::WrappingIntegerAdd {
                            left: loop_acc.id,
                            right: loop_i.id,
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(7).unwrap(),
                        OperationResult::Scalar(next_i),
                        OperationKind::WrappingIntegerAdd {
                            left: loop_i.id,
                            right: one.id,
                        },
                    ),
                ]
                .into(),
                terminator: Terminator::Jump {
                    edge: EdgeId::new(4).unwrap(),
                    target: b2,
                    arguments: vec![next_i.id, next_acc.id].into(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    structural_arguments: Default::default(),
                    cleanup_actions: Default::default(),
                },
                assembly_exit: None,
            },
            Block {
                id: b4,
                parameters: Default::default(),
                erased_scalar_formals: Default::default(),
                erased_proof_formals: Default::default(),
                structural_parameters: Default::default(),
                operations: vec![Operation::unsuspended(
                    OperationId::new(8).unwrap(),
                    OperationResult::Scalar(final_out),
                    OperationKind::Call {
                        callee: callee_id,
                        arguments: vec![loop_acc.id].into(),
                        erased_arguments: Default::default(),
                        erased_proof_arguments: Default::default(),
                        requirement_obligations: Default::default(),
                        crash_continuations: Default::default(),
                    },
                )]
                .into(),
                terminator: Terminator::Return {
                    edge: EdgeId::new(5).unwrap(),
                    value: final_out.id,
                    cleanup_actions: Default::default(),
                },
                assembly_exit: None,
            },
        ]
        .into();

        let blocks_admitted = wrap_fixture(module.clone());
        let slab_admitted = wrap_fixture(pack_and_clear(&module));

        let blocks_program = publish_fixture(&blocks_admitted);
        let slab_program = publish_fixture(&slab_admitted);
        assert_eq!(
            slab_program.synchronization_vm().unwrap(),
            blocks_program.synchronization_vm().unwrap(),
            "synchronization_vm manifest must match between &[Block] and cleared-blocks WaveBodySlab"
        );

        let (blocks_status, blocks_units) = run_to_completion(&blocks_admitted);
        let (slab_status, slab_units) = run_to_completion(&slab_admitted);
        let (compiled_blocks_status, compiled_blocks_units) =
            run_to_completion(&blocks_program.program);
        let (compiled_slab_status, compiled_slab_units) = run_to_completion(&slab_program.program);
        let expected = TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Integer {
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(25),
            },
        ));
        assert_eq!(blocks_status.unwrap(), expected);
        assert_eq!(slab_status.unwrap(), expected);
        assert_eq!(compiled_blocks_status.unwrap(), expected);
        assert_eq!(compiled_slab_status.unwrap(), expected);
        assert_eq!(slab_units, blocks_units);
        assert_eq!(compiled_slab_units, compiled_blocks_units);
    }

    #[test]
    fn wave_body_slab_matches_blocks_on_execution_site_errors() {
        let mut module = (**empty_program().catalogs).clone();
        let max_val = u64_decl(1);
        let one = u64_decl(2);
        let overflow = u64_decl(3);
        let entry = &mut module.machines[0];
        entry.contract.result = TerminalMachineResult::Scalar(overflow);
        entry.blocks[0].operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(max_val),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(u128::from(u64::MAX)),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(one),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(1),
                },
            ),
            Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Scalar(overflow),
                OperationKind::ExactIntegerAdd {
                    left: max_val.id,
                    right: one.id,
                    obligation: ObligationId::new(1).unwrap(),
                },
            ),
        ]
        .into();
        entry.blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: overflow.id,
            cleanup_actions: Default::default(),
        };

        let blocks_admitted = wrap_fixture(module.clone());
        let slab_admitted = wrap_fixture(pack_and_clear(&module));
        let blocks_program = publish_fixture(&blocks_admitted);
        let slab_program = publish_fixture(&slab_admitted);
        let (blocks_err, _) = run_to_completion(&blocks_admitted);
        let (slab_err, _) = run_to_completion(&slab_admitted);
        let (compiled_blocks_err, _) = run_to_completion(&blocks_program.program);
        let (compiled_slab_err, _) = run_to_completion(&slab_program.program);
        assert_eq!(
            slab_err.unwrap_err(),
            blocks_err.unwrap_err(),
            "ExecutionSite error must match identically on uncompiled loop when machine.blocks is cleared"
        );
        assert_eq!(
            compiled_slab_err.unwrap_err(),
            compiled_blocks_err.unwrap_err(),
            "ExecutionSite error must match identically on compiled VM loop when machine.blocks is cleared"
        );
    }

    #[test]
    fn wave_body_slab_matches_blocks_on_real_psi_fixtures() {
        for relative in [
            "/../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi",
            "/../../../tests/fixtures/providers/pass/source_provider_choices/reached_default.psi",
        ] {
            let path = format!("{}{relative}", env!("CARGO_MANIFEST_DIR"));
            let bytes = std::fs::read(&path).unwrap();
            let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
            let module = artifact.view().module().clone();
            let mut packed = module.clone();
            // Keep `wave_bodies` populated so `MachineBodyView` takes the
            // `WaveBodySlab` path on every interpreter read while upstream
            // `terminal_semantics::ModuleAnalyses` / `check_package_sites`
            // (cut over separately in W1A) still inspect `blocks`.
            packed.pack_wave_bodies();
            assert!(!packed.wave_bodies.is_empty());
            let blocks_admitted = wrap_fixture(module);
            let slab_admitted = wrap_fixture(packed);
            let blocks_program = publish_fixture(&blocks_admitted);
            let slab_program = publish_fixture(&slab_admitted);
            assert_eq!(
                slab_program.synchronization_vm().unwrap(),
                blocks_program.synchronization_vm().unwrap(),
                "synchronization_vm mismatch on fixture {relative}"
            );
            assert_eq!(
                crate::engine::capabilities::check(
                    &slab_admitted,
                    crate::engine::capabilities::TerminalExecutionRequirementsRequest::default(),
                ),
                crate::engine::capabilities::check(
                    &blocks_admitted,
                    crate::engine::capabilities::TerminalExecutionRequirementsRequest::default(),
                ),
                "capability requirements mismatch on fixture {relative}"
            );
        }
    }
}
