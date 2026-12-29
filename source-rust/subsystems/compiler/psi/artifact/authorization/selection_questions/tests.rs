// Unit tests for Build/Product selection authority, invocation consent, emitted-call join coverage, and folded-cycle origins.

use super::*;
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, InvocationSite, OperationId, PackageKeyIdentity,
};
use terminal_psi::{
    Block, CheckedMachineDeclaration, MachineContract, NominalDeclarationIdentity, Operation,
    OperationResult, TerminalIdentityTableBuilder, TerminalMachine, TerminalMachineResult,
    Terminator,
};

fn package(byte: u8) -> DeclarationCustody {
    DeclarationCustody::Package(PackageKeyIdentity::from_digest([byte; 32]).unwrap())
}

fn declaration_row(
    identity: &str,
    custody: DeclarationCustody,
    purpose: SelectionPurpose,
) -> SelectionDeclaration {
    SelectionDeclaration {
        identity: identity.into(),
        callable_identity: None,
        name: identity.into(),
        custody,
        purpose,
    }
}

fn source_question(
    owner: SelectionDeclarationId,
    selected: SelectionReference,
    purpose: SelectionPurpose,
) -> SelectionQuestion {
    SelectionQuestion {
        form: SelectionForm::Semantic { ordinal: 1 },
        occurrence: SelectionOccurrence {
            lexical_owner: owner,
            node: SelectionNode::Expression {
                index: 1,
                generation: 1,
            },
        },
        selected,
        purpose,
        role: SelectionRole::Type,
    }
}

struct PackageEdge {
    owner: PackageKeyIdentity,
}
impl DeclarationSelectionAuthority for PackageEdge {
    fn allows_declaration_selection(
        &self,
        requester: PackageKeyIdentity,
        owner: PackageKeyIdentity,
    ) -> bool {
        DeclarationCustody::Package(requester) == package(1) && owner == self.owner
    }
    fn package_label(&self, key: PackageKeyIdentity) -> String {
        format!("{key:?}")
    }
}

struct CapturedQuestion {
    artifact: terminal_codec::TerminalExecutionIdentity,
    question: SelectionQuestionId,
}
impl InvocationSelectionConsent for CapturedQuestion {
    fn allows_question(
        &self,
        artifact: terminal_codec::TerminalExecutionView<'_>,
        question: SelectionQuestionId,
    ) -> bool {
        self.artifact == artifact.custody_identity() && self.question == question
    }
}

fn admit_selection_questions<A: DeclarationSelectionAuthority + ?Sized>(
    module: &TerminalModule,
    packet: &SelectionQuestions,
    authorities: &SelectionAuthorities<'_, A>,
) -> Result<(), String> {
    admit_questions(
        module,
        packet,
        authorities,
        None::<(terminal_codec::TerminalExecutionView<'_>, &CapturedQuestion)>,
    )
}

#[test]
fn each_source_question_uses_its_actual_dependency_purpose() {
    let module = TerminalModule::declarations();
    let build_edge = PackageEdge {
        owner: PackageKeyIdentity::from_digest([2; 32]).unwrap(),
    };
    let product_edge = PackageEdge {
        owner: PackageKeyIdentity::from_digest([3; 32]).unwrap(),
    };
    let authorities = SelectionAuthorities {
        build: Some(&build_edge),
        product: Some(&product_edge),
    };
    for purpose in [SelectionPurpose::Build, SelectionPurpose::Product] {
        let mut packet = SelectionQuestions::default();
        let caller = packet
            .declarations
            .push(declaration_row("caller", package(1), purpose));
        let helper = packet.declarations.push(declaration_row(
            "helper",
            package(2),
            SelectionPurpose::Product,
        ));
        packet.questions.push(source_question(
            caller,
            SelectionReference::Declaration(helper),
            purpose,
        ));
        // Type-only and other generic-form reads still require an edge.
        assert_eq!(
            admit_selection_questions(&module, &packet, &authorities).is_ok(),
            purpose == SelectionPurpose::Build
        );
        packet.declarations.get_mut(helper).unwrap().custody = package(3);
        assert_eq!(
            admit_selection_questions(&module, &packet, &authorities).is_ok(),
            purpose == SelectionPurpose::Product
        );
        packet.declarations.get_mut(helper).unwrap().purpose = SelectionPurpose::Build;
        assert!(
            admit_selection_questions(&module, &packet, &authorities)
                .unwrap_err()
                .contains("wrong Build/Product source context")
        );
    }
}

#[test]
fn deferred_product_inputs_are_inert_and_cannot_be_ordinary_reads() {
    let mut packet = SelectionQuestions::default();
    let caller = packet.declarations.push(declaration_row(
        "build",
        package(1),
        SelectionPurpose::Build,
    ));
    let input = [7; 32];
    let mut row = source_question(
        caller,
        SelectionReference::ProductInput {
            input_selection: input,
        },
        SelectionPurpose::Product,
    );
    row.role = SelectionRole::ProductDesignation(SelectionProductDesignation {
        site: None,
        operand: 2,
        input_selection: input,
        static_application: None,
    });
    let question = packet.questions.push(row);
    let module = TerminalModule::declarations();
    let authorities: SelectionAuthorities<'_> = SelectionAuthorities {
        build: None,
        product: None,
    };
    assert!(admit_selection_questions(&module, &packet, &authorities).is_ok());
    // This row belongs to a generic form's own check, which emits no Build
    // call; it cannot borrow a site from the published module.
    let SelectionRole::ProductDesignation(designation) =
        &mut packet.questions.get_mut(question).unwrap().role
    else {
        unreachable!()
    };
    designation.site = Some(BuildCallSite {
        machine: MachineId::new(1).unwrap(),
        operation: OperationId::new(1).unwrap(),
        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
    });
    assert!(
        admit_selection_questions(&module, &packet, &authorities)
            .unwrap_err()
            .contains("Build site outside its own form")
    );
    packet.questions.get_mut(question).unwrap().role = SelectionRole::Executable;
    assert!(
        admit_selection_questions(&module, &packet, &authorities)
            .unwrap_err()
            .contains("outside its designated operand")
    );
}

#[test]
fn invocation_consent_is_exact_and_confined_to_build_source_questions() {
    let invocation = || {
        let mut module = TerminalModule::declarations();
        module.identities = TerminalIdentityTableBuilder::for_invocation().build();
        terminal_codec::InvocationTerminalCode::new(module).unwrap()
    };
    let code = invocation();
    let other = invocation();
    assert_eq!(code.view().identity(), other.view().identity());
    let authorities: SelectionAuthorities<'_> = SelectionAuthorities {
        build: None,
        product: None,
    };
    let mut packet = SelectionQuestions::default();
    let caller = packet.declarations.push(declaration_row(
        "canonical-build-requester",
        DeclarationCustody::UnownedUser,
        SelectionPurpose::Build,
    ));
    packet.declarations.get_mut(caller).unwrap().name = "authored Build root".into();
    let target = packet.declarations.push(declaration_row(
        "canonical-build-helper",
        DeclarationCustody::UnownedUser,
        SelectionPurpose::Build,
    ));
    let id = packet.questions.push(source_question(
        caller,
        SelectionReference::Declaration(target),
        SelectionPurpose::Build,
    ));
    let consent = CapturedQuestion {
        artifact: code.view().custody_identity(),
        question: id,
    };
    let admit = |packet: &SelectionQuestions| {
        admit_selection_questions_with_consent(code.view(), packet, &authorities, Some(&consent))
    };
    let refused =
        admit_selection_questions(code.view().module(), &packet, &authorities).unwrap_err();
    for context in [
        "canonical-build-requester",
        "authored Build root",
        "Build",
        "Expression",
        "Type",
        "user source without reconciled package custody",
    ] {
        assert!(refused.contains(context), "{refused}");
    }
    assert!(refused.contains(&format!("question {id}")), "{refused}");
    assert!(admit(&packet).is_ok());
    assert!(
        admit_selection_questions_with_consent(
            code.view(),
            &packet,
            &authorities,
            None::<&CapturedQuestion>
        )
        .is_err()
    );
    let wrong_question = CapturedQuestion {
        artifact: code.view().custody_identity(),
        question: SelectionQuestionId::new(id.get() + 1).unwrap(),
    };
    assert!(
        admit_selection_questions_with_consent(
            code.view(),
            &packet,
            &authorities,
            Some(&wrong_question),
        )
        .is_err()
    );
    assert!(
        admit_selection_questions_with_consent(
            other.view(),
            &packet,
            &authorities,
            Some(&consent),
        )
        .is_err()
    );
    let module = TerminalModule::declarations();
    let optimization =
        terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let portable =
        terminal_codec::CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap();
    let portable_view: terminal_codec::TerminalExecutionView<'_> = portable.view().into();
    let portable_consent = CapturedQuestion {
        artifact: portable_view.custody_identity(),
        question: id,
    };
    assert!(
        admit_selection_questions_with_consent(
            portable_view,
            &packet,
            &authorities,
            Some(&portable_consent),
        )
        .is_err()
    );

    for (custody, purpose, allowed) in [
        (
            DeclarationCustody::UnownedUser,
            SelectionPurpose::Build,
            true,
        ),
        (
            DeclarationCustody::Toolchain,
            SelectionPurpose::Product,
            true,
        ),
        (
            DeclarationCustody::UnownedUser,
            SelectionPurpose::Product,
            false,
        ),
        (package(1), SelectionPurpose::Product, false),
        (DeclarationCustody::Missing, SelectionPurpose::Build, false),
        (
            DeclarationCustody::ToolchainContract,
            SelectionPurpose::Build,
            false,
        ),
    ] {
        let selected = packet.declarations.get_mut(target).unwrap();
        selected.custody = custody;
        selected.purpose = purpose;
        assert_eq!(admit(&packet).is_ok(), allowed, "{custody:?} {purpose:?}");
        if custody == DeclarationCustody::Toolchain {
            assert!(
                admit_selection_questions_with_consent(
                    code.view(),
                    &packet,
                    &authorities,
                    None::<&CapturedQuestion>,
                )
                .is_err()
            );
        }
    }
    packet.declarations.get_mut(target).unwrap().custody = DeclarationCustody::UnownedUser;
    packet.declarations.get_mut(target).unwrap().purpose = SelectionPurpose::Build;
    for custody in [
        DeclarationCustody::Missing,
        DeclarationCustody::ToolchainContract,
        DeclarationCustody::Toolchain,
        package(1),
    ] {
        packet.declarations.get_mut(caller).unwrap().custody = custody;
        assert!(admit(&packet).is_err(), "{custody:?}");
    }
    packet.declarations.get_mut(caller).unwrap().custody = DeclarationCustody::UnownedUser;
    packet.declarations.get_mut(caller).unwrap().purpose = SelectionPurpose::Product;
    assert!(
        admit(&packet)
            .unwrap_err()
            .contains("changes its lexical source purpose")
    );
    packet.questions.get_mut(id).unwrap().purpose = SelectionPurpose::Product;
    packet.declarations.get_mut(target).unwrap().purpose = SelectionPurpose::Product;
    assert!(admit(&packet).is_err());
    packet.declarations.get_mut(caller).unwrap().purpose = SelectionPurpose::Build;
    assert!(admit(&packet).is_err());

    let input = [7; 32];
    let question = packet.questions.get_mut(id).unwrap();
    question.role = SelectionRole::ProductDesignation(SelectionProductDesignation {
        site: None,
        operand: 2,
        input_selection: input,
        static_application: None,
    });
    // Even a designated row cannot select an unowned Product declaration.
    assert!(admit(&packet).is_err());
    packet.questions.get_mut(id).unwrap().selected = SelectionReference::ProductInput {
        input_selection: input,
    };
    assert!(admit(&packet).is_ok());
    assert!(admit_selection_questions(code.view().module(), &packet, &authorities).is_err());
    packet.questions.get_mut(id).unwrap().role = SelectionRole::Type;
    assert!(
        admit(&packet)
            .unwrap_err()
            .contains("outside its designated operand")
    );

    // Owned requests still use ordinary package policy, even with consent.
    packet.questions.get_mut(id).unwrap().purpose = SelectionPurpose::Build;
    packet.questions.get_mut(id).unwrap().selected = SelectionReference::Declaration(target);
    packet.declarations.get_mut(caller).unwrap().custody = package(1);
    packet.declarations.get_mut(target).unwrap().custody = package(2);
    assert!(admit(&packet).is_err());
    packet.declarations.get_mut(target).unwrap().custody = package(1);
    packet.declarations.get_mut(target).unwrap().purpose = SelectionPurpose::Build;
    assert!(admit_selection_questions(code.view().module(), &packet, &authorities).is_ok());
}

fn machine(id: MachineId, identity: terminal_psi::TerminalIdentityIndex) -> TerminalMachine {
    let block = BlockId::new(1).unwrap();
    TerminalMachine {
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id,
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: block,
        blocks: vec![Block::plain(
            block,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        )]
        .into(),
        contract: MachineContract {
            declaration: Some(CheckedMachineDeclaration {
                crypto_round: None,
                machine: NominalDeclarationIdentity::new(identity),
                state: NominalDeclarationIdentity::new(identity),
                semantic_declaration: identity,
                parameter_types: Vec::new(),
                callable: identity,
                result_type: terminal_psi::TerminalIdentityIndex::ABSENT,
                contract: [1; 32],
                published_may_suspend: false,
                published_may_block: false,
                specialization: None,
            }),
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: TerminalMachineResult::Unit,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            closed_reach_application: Default::default(),
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
            content_entry_claims: Vec::new(),
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
    }
}

#[test]
fn every_emitted_call_keeps_its_actual_source_selection() {
    let mut module = TerminalModule::declarations();
    let mut identities = TerminalIdentityTableBuilder::default();
    let mut packet = SelectionQuestions::default();
    let mut sources = Vec::new();
    for (index, name) in ["caller", "target", "decoy"].iter().enumerate() {
        let id = MachineId::new(index as u64 + 1).unwrap();
        module.machines.push(machine(id, identities.intern(name)));
        let source =
            packet
                .declarations
                .push(declaration_row(name, package(1), SelectionPurpose::Build));
        packet.joins.push(SelectionJoin::Machine {
            declaration: source,
            machine: id,
            head: BlockId::new(1).unwrap(),
        });
        sources.push(source);
    }
    module.identities = identities.build();
    let caller = module.machines[0].id;
    let target = module.machines[1].id;
    module.machines[0].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: target,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        ));
    let mut row = source_question(
        sources[0],
        SelectionReference::Declaration(sources[1]),
        SelectionPurpose::Build,
    );
    row.form = SelectionForm::Published;
    row.role = SelectionRole::Executable;
    let question = packet.questions.push(row);
    let join = SelectionJoin::Invocation {
        question,
        original_caller: sources[0],
        machine: caller,
        site: CallableInvocationSite::Invocation(InvocationSite::Operation(
            OperationId::new(1).unwrap(),
        )),
        target: SelectionCallTarget::Declared(TargetMachineCallable::Machine(target)),
    };
    packet.joins.push(join);
    assert!(validate_selection_questions(&module, &packet).is_ok());
    packet.questions.get_mut(question).unwrap().selected =
        SelectionReference::Declaration(sources[2]);
    assert!(
        validate_selection_questions(&module, &packet)
            .unwrap_err()
            .contains("exact selected source declaration")
    );
    packet.questions.get_mut(question).unwrap().selected = SelectionReference::RuntimeContract {
        identity: "an unrelated structural callable contract".into(),
    };
    assert!(
        validate_selection_questions(&module, &packet)
            .unwrap_err()
            .contains("actual callable contract")
    );
    packet.questions.get_mut(question).unwrap().selected =
        SelectionReference::Declaration(sources[1]);
    packet.joins.pop();
    assert!(
        validate_selection_questions(&module, &packet)
            .unwrap_err()
            .contains("lacks its exact source selection question")
    );
}

#[test]
fn authority_walks_follow_the_evaluated_machine_and_leave_unused_code_out() {
    use semantic_vocabulary::{
        CallableContractId, MachineDescriptorId, ScalarQualificationSetId, ScalarType, ValueId,
    };
    use terminal_psi::{
        TerminalCallableContract, TerminalCallableEnvelope, TerminalCallableTermination,
        TerminalMachineDescriptor, TerminalMachineDescriptorOrigin, ValueDeclaration,
    };
    let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
    let mut identities = TerminalIdentityTableBuilder::default();
    for (index, name) in ["caller", "selected", "unused"].iter().enumerate() {
        module.machines.push(machine(
            MachineId::new(index as u64 + 1).unwrap(),
            identities.intern(name),
        ));
    }
    let contract = CallableContractId::new(1).unwrap();
    let identity = identities.intern("closed no-argument callable");
    module
        .execution
        .callables
        .contracts
        .push(TerminalCallableContract {
            id: contract,
            identity,
            requirement: None,
            scalar_parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: terminal_psi::BoundaryMachineResult::Unit,
            proof_result: TerminalMachineResult::Unit,
            entry_claim_paths: Vec::new(),
            result_claim_paths: Vec::new(),
            result_reference_regions: Vec::new(),
            proof: MachineContract::empty(ContractId::new(1).unwrap()),
            evidence_contract: Vec::new(),
            envelope: TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::NotGuaranteed,
            },
        });
    for ordinal in 1..=2 {
        let descriptor = MachineDescriptorId::new(ordinal).unwrap();
        module
            .execution
            .callables
            .descriptors
            .push(TerminalMachineDescriptor {
                id: descriptor,
                contract,
                machine: MachineId::new(ordinal + 1).unwrap(),
                origin: TerminalMachineDescriptorOrigin {
                    application: identity,
                    conformance: None,
                    requirement: None,
                },
                refinement_obligations: Vec::new(),
                refinement_evidence: Vec::new(),
            });
        module.machines[0].blocks[0]
            .operations
            .push(Operation::unsuspended(
                OperationId::new(ordinal).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: ValueId::new(ordinal).unwrap(),
                    scalar_type: ScalarType::Callable(contract),
                    qualifications: ScalarQualificationSetId::ZERO,
                }),
                OperationKind::SelectMachine { descriptor },
            ));
    }
    module.identities = identities.build();
    module.machines[0].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Unit,
            OperationKind::CallMachine {
                callee: ValueId::new(1).unwrap(),
                contract,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        ));
    let walk = |module: &TerminalModule| {
        terminal_semantics::synchronous_calls::SynchronousCallGraph::new(module)
            .unwrap()
            .from_root(MachineId::new(1).unwrap())
            .map(|closure| {
                closure
                    .machines
                    .iter()
                    .map(|machine| machine.id)
                    .collect::<Vec<_>>()
            })
    };
    assert_eq!(
        walk(&module).unwrap(),
        vec![MachineId::new(1).unwrap(), MachineId::new(2).unwrap()]
    );
    let OperationKind::CallMachine { callee, .. } =
        &mut module.machines[0].blocks[0].operations[2].kind
    else {
        unreachable!()
    };
    *callee = ValueId::new(2).unwrap();
    assert_eq!(
        walk(&module).unwrap(),
        vec![MachineId::new(1).unwrap(), MachineId::new(3).unwrap()]
    );
    let OperationKind::CallMachine { callee, .. } =
        &mut module.machines[0].blocks[0].operations[2].kind
    else {
        unreachable!()
    };
    *callee = ValueId::new(99).unwrap();
    assert!(walk(&module).is_err());
}

#[test]
fn a_folded_cycle_machine_starts_its_own_declaration_at_entry_and_folded_head() {
    // Nested machines that call one another in a cycle are folded into each
    // machine of the cycle, so a machine's own declaration starts both at its
    // entry and at its folded head. No other repeated origin is admitted.
    let mut module = TerminalModule::declarations();
    let mut identities = TerminalIdentityTableBuilder::default();
    let mut packet = SelectionQuestions::default();
    let id = MachineId::new(1).unwrap();
    let mut body = machine(id, identities.intern("cycle"));
    for (block, edge) in [(2, 2), (3, 3)] {
        body.blocks.push(Block::plain(
            BlockId::new(block).unwrap(),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(edge).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        ));
    }
    module.machines.push(body);
    module.identities = identities.build();
    let source = packet.declarations.push(declaration_row(
        "cycle",
        package(1),
        SelectionPurpose::Build,
    ));
    let join = |head| SelectionJoin::Machine {
        declaration: source,
        machine: id,
        head: BlockId::new(head).unwrap(),
    };
    packet.joins.push(join(1));
    packet.joins.push(join(2));
    assert!(validate_selection_questions(&module, &packet).is_ok());

    packet.joins.push(join(2));
    assert!(
        validate_selection_questions(&module, &packet)
            .unwrap_err()
            .contains("repeats a machine origin")
    );
    packet.joins.pop();
    packet.joins.push(join(3));
    assert!(
        validate_selection_questions(&module, &packet)
            .unwrap_err()
            .contains("repeats a machine origin")
    );
    packet.joins.clear();
    packet.joins.push(join(2));
    packet.joins.push(join(3));
    assert!(validate_selection_questions(&module, &packet).is_err());
}

#[test]
fn machine_heads_require_unique_declarations_and_calls_require_entry_origin() {
    use semantic_vocabulary::{
        CallableContractId, MachineDescriptorId, ScalarQualificationSetId, ScalarType, ValueId,
    };
    use terminal_psi::{
        TerminalCallableContract, TerminalCallableEnvelope, TerminalCallableTermination,
        TerminalMachineDescriptor, TerminalMachineDescriptorOrigin, ValueDeclaration,
    };

    let mut module = TerminalModule::declarations();
    let mut identities = TerminalIdentityTableBuilder::default();
    let mut packet = SelectionQuestions::default();

    let caller_id = MachineId::new(1).unwrap();
    let target_id = MachineId::new(2).unwrap();
    let caller_name = identities.intern("caller");
    let target_name = identities.intern("target");
    let contract_name = identities.intern("closed callable");

    let mut caller_machine = machine(caller_id, caller_name);
    let mut target_machine = machine(target_id, target_name);
    target_machine.blocks.push(Block::plain(
        BlockId::new(2).unwrap(),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(2).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    ));

    let contract = CallableContractId::new(1).unwrap();
    let descriptor = MachineDescriptorId::new(1).unwrap();
    module
        .execution
        .callables
        .contracts
        .push(TerminalCallableContract {
            id: contract,
            identity: contract_name,
            requirement: None,
            scalar_parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: terminal_psi::BoundaryMachineResult::Unit,
            proof_result: TerminalMachineResult::Unit,
            entry_claim_paths: Vec::new(),
            result_claim_paths: Vec::new(),
            result_reference_regions: Vec::new(),
            proof: MachineContract::empty(ContractId::new(1).unwrap()),
            evidence_contract: Vec::new(),
            envelope: TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::NotGuaranteed,
            },
        });
    module
        .execution
        .callables
        .descriptors
        .push(TerminalMachineDescriptor {
            id: descriptor,
            contract,
            machine: target_id,
            origin: TerminalMachineDescriptorOrigin {
                application: contract_name,
                conformance: None,
                requirement: None,
            },
            refinement_obligations: Vec::new(),
            refinement_evidence: Vec::new(),
        });

    caller_machine.blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: target_id,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        ));
    caller_machine.blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: ValueId::new(1).unwrap(),
                scalar_type: ScalarType::Callable(contract),
                qualifications: ScalarQualificationSetId::ZERO,
            }),
            OperationKind::SelectMachine { descriptor },
        ));
    module.machines.push(caller_machine);
    module.machines.push(target_machine);
    module.identities = identities.build();

    let caller_declaration = packet.declarations.push(declaration_row(
        "caller",
        package(1),
        SelectionPurpose::Product,
    ));
    let target_declaration = packet.declarations.push(declaration_row(
        "target",
        package(2),
        SelectionPurpose::Product,
    ));
    let folded_helper_declaration = packet.declarations.push(declaration_row(
        "folded_helper",
        package(1),
        SelectionPurpose::Product,
    ));

    let mut call_question = source_question(
        caller_declaration,
        SelectionReference::Declaration(target_declaration),
        SelectionPurpose::Product,
    );
    call_question.form = SelectionForm::Published;
    call_question.role = SelectionRole::Executable;
    let call_qid = packet.questions.push(call_question);

    let mut desc_question = source_question(
        caller_declaration,
        SelectionReference::Declaration(target_declaration),
        SelectionPurpose::Product,
    );
    desc_question.form = SelectionForm::Published;
    desc_question.role = SelectionRole::MachineValue;
    let desc_qid = packet.questions.push(desc_question);

    packet.joins.push(SelectionJoin::Machine {
        declaration: caller_declaration,
        machine: caller_id,
        head: BlockId::new(1).unwrap(),
    });
    packet.joins.push(SelectionJoin::Machine {
        declaration: target_declaration,
        machine: target_id,
        head: BlockId::new(1).unwrap(),
    });
    packet.joins.push(SelectionJoin::Machine {
        declaration: folded_helper_declaration,
        machine: target_id,
        head: BlockId::new(2).unwrap(),
    });
    packet.joins.push(SelectionJoin::Invocation {
        question: call_qid,
        original_caller: caller_declaration,
        machine: caller_id,
        site: CallableInvocationSite::Invocation(InvocationSite::Operation(
            OperationId::new(1).unwrap(),
        )),
        target: SelectionCallTarget::Declared(TargetMachineCallable::Machine(target_id)),
    });
    packet.joins.push(SelectionJoin::Descriptor {
        question: desc_qid,
        machine: caller_id,
        operation: OperationId::new(2).unwrap(),
        descriptor,
        selected: target_declaration,
    });

    // Baseline with distinct heads and target entry declaration selected is valid.
    assert!(validate_selection_questions(&module, &packet).is_ok());

    // Direct call cannot attribute execution to a folded non-entry helper inside `target`.
    let mut bad_call = packet.clone();
    bad_call.questions.get_mut(call_qid).unwrap().selected =
        SelectionReference::Declaration(folded_helper_declaration);
    assert!(
        validate_selection_questions(&module, &bad_call)
            .unwrap_err()
            .contains("exact selected source declaration")
    );

    // Machine descriptor cannot attribute execution to a folded non-entry helper inside `target`.
    let mut bad_desc = packet.clone();
    bad_desc.questions.get_mut(desc_qid).unwrap().selected =
        SelectionReference::Declaration(folded_helper_declaration);
    if let SelectionJoin::Descriptor { selected, .. } = bad_desc.joins.last_mut().unwrap() {
        *selected = folded_helper_declaration;
    }
    assert!(
        validate_selection_questions(&module, &bad_desc)
            .unwrap_err()
            .contains("original selected declaration")
    );

    // Two distinct declarations cannot share the same `(machine, head)` block.
    let mut colliding_head = packet;
    colliding_head.joins.push(SelectionJoin::Machine {
        declaration: folded_helper_declaration,
        machine: target_id,
        head: BlockId::new(1).unwrap(),
    });
    assert!(
        validate_selection_questions(&module, &colliding_head)
            .unwrap_err()
            .contains("assigns multiple declarations to one machine head")
    );
}
