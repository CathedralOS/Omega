    use super::*;
    use language_core::atomic::MemoryOrdering;
    use semantic_vocabulary::{
        ContractId, CrashCause, EdgeId, IntegerSign, IntegerType, IntegerValue, ScalarType,
        StructuralPlaceKind, StructuralTypeId, Termination, ValueId,
    };
    use terminal_psi::{
        Block, CrashRouteBucket, MachineContract, Operation, OperationResult,
        RegisterTargetApplicability, StructuralAccess, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralPathSegment, StructuralPlaceDeclaration,
        TerminalIdentityIndex, TerminalMachineResult, ValueDeclaration,
    };

    fn fallible_then_store_module(may_crash: bool) -> TerminalModule {
        let entry_id = MachineId::new(1).unwrap();
        let fallible_id = MachineId::new(2).unwrap();
        let state_ty = StructuralTypeId::new(1).unwrap();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));

        let p_shared = PlaceId::new(1).unwrap();
        let b_entry = BlockId::new(1).unwrap();
        let v_one = ValueId::new(1).unwrap();

        let mut entry_block = Block::plain(
            b_entry,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: fallible_id,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        ));
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_one,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ));
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_shared,
                path: vec![field(1)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));

        let mut entry_contract = MachineContract::empty(ContractId::new(1).unwrap());
        entry_contract.termination = Termination::Terminates;
        entry_contract.result = TerminalMachineResult::Unit;
        entry_contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: p_shared,
            position: 0,
            structural_type: state_ty,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        }];
        let entry_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: entry_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_shared,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_entry,
            blocks: vec![entry_block],
            contract: entry_contract,
        };

        let b_fallible = BlockId::new(2).unwrap();
        let fallible_block = Block::plain(
            b_fallible,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(2).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        let mut fallible_contract = MachineContract::empty(ContractId::new(2).unwrap());
        fallible_contract.termination = Termination::Terminates;
        fallible_contract.result = TerminalMachineResult::Unit;
        if may_crash {
            fallible_contract.crash_routes = vec![CrashRouteBucket {
                cause: CrashCause::Abort,
                alternatives: Vec::new(),
            }];
        }
        let fallible_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: fallible_id,
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_fallible,
            blocks: vec![fallible_block],
            contract: fallible_contract,
        };

        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![entry_machine, fallible_machine];
        module
    }

    #[test]
    fn fallible_predecessor_keeps_exit_guaranteed_writes_empty() {
        let no_boundary = |_: BoundaryMachineId| None;

        let crashing = fallible_then_store_module(true);
        let mut analyzer = Analyzer::new(&crashing, &no_boundary);
        let body = analyzer
            .summarize_machine(MachineId::new(1).unwrap(), MaskState::MayUnmasked)
            .expect("entry analysis should succeed");
        assert!(
            body.summary.guaranteed_writes.is_empty(),
            "a write after a potentially crashing call must not enter exit guaranteed_writes"
        );

        let total = fallible_then_store_module(false);
        let mut analyzer = Analyzer::new(&total, &no_boundary);
        let body = analyzer
            .summarize_machine(MachineId::new(1).unwrap(), MaskState::MayUnmasked)
            .expect("entry analysis should succeed");
        assert_eq!(
            body.summary.guaranteed_writes,
            vec![LockSubject {
                parameter: 0,
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(1))],
            }],
            "a write after a non-crashing call enters exit guaranteed_writes"
        );
    }

    #[test]
    fn cycle_wait_atomics_excludes_non_cycle_observations_and_checks_post_wait_backing() {
        let entry_id = MachineId::new(1).unwrap();
        let state_ty = StructuralTypeId::new(1).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));
        let b_wait = BoundaryMachineId::new(1).unwrap();
        let b_wake = BoundaryMachineId::new(2).unwrap();

        let p_shared = PlaceId::new(1).unwrap();
        let b_entry = BlockId::new(1).unwrap();
        let mut entry_block = Block::plain(
            b_entry,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        let shared_arg = StructuralArgument {
            place: p_shared,
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
        };
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: b_wait,
                arguments: Vec::new(),
                structural_arguments: vec![shared_arg.clone()],
                requirement_obligations: Vec::new(),
                completion_receipts: Vec::new(),
            },
        ));
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: b_wake,
                arguments: Vec::new(),
                structural_arguments: vec![shared_arg],
                requirement_obligations: Vec::new(),
                completion_receipts: Vec::new(),
            },
        ));
        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.termination = Termination::NoGuarantee;
        contract.result = TerminalMachineResult::Unit;
        contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: p_shared,
            position: 0,
            structural_type: state_ty,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        }];
        let machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: entry_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_shared,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_entry,
            blocks: vec![entry_block],
            contract,
        };
        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![machine];

        let f1 = LockSubject {
            parameter: 0,
            path: vec![field(1)],
        };
        let waiter_summary = std::sync::Arc::new(LockOrderSummary {
            observed_atomics: Some(vec![f1.clone()]),
            cycle_wait_formals: vec![0],
            cycle_wait_atomics: Some(vec![f1.clone()]),
            ..LockOrderSummary::default()
        });
        // Non-cycle waker/spawner whose `observed_atomics` is `None`: must not
        // pollute `wrapper`'s `cycle_wait_atomics`.
        let waker_summary = std::sync::Arc::new(LockOrderSummary {
            observed_atomics: None,
            cycle_wait_formals: Vec::new(),
            cycle_wait_atomics: Some(Vec::new()),
            ..LockOrderSummary::default()
        });
        let boundary = |slot: BoundaryMachineId| {
            if slot == b_wait {
                Some(SelectedCall::ImportedLockOrder(waiter_summary.clone()))
            } else if slot == b_wake {
                Some(SelectedCall::ImportedLockOrder(waker_summary.clone()))
            } else {
                None
            }
        };
        let mut analyzer = Analyzer::new(&module, &boundary);
        let body = analyzer
            .summarize_machine(entry_id, MaskState::MayUnmasked)
            .expect("wrapper summary should succeed");
        assert_eq!(body.summary.cycle_wait_formals, vec![0]);
        assert_eq!(body.summary.cycle_wait_atomics, Some(vec![f1]));

        // Positive & negative twins for post-wait async backing against `cycle_wait_atomics`:
        let local_arg = StructuralArgument {
            place: p_shared,
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
        };
        let mut places = Facts::default();
        places.insert(
            p_shared,
            LockBinding::Resource(LockTargets::One(LockResource::local(0, Vec::new()))),
        );
        let backed_ok = vec![AsyncBackedField {
            mutated: LockResource::local(0, vec![field(1)]),
            blocked_on: Some(vec![LockResource::local(0, vec![field(2)])]),
        }];
        let mut caller_formals = Vec::new();
        let mut unresolved = None;
        propagate_cycle_wait_formals(
            &body.summary.cycle_wait_formals,
            body.summary.cycle_wait_atomics.as_deref(),
            std::slice::from_ref(&local_arg),
            &places,
            entry_id,
            OperationId::new(1).unwrap(),
            &backed_ok,
            &[LockResource::local(0, vec![field(2)])],
            &mut caller_formals,
            &mut unresolved,
        );
        assert!(
            unresolved.is_none(),
            "post-wait async backing with discharged wait cell must pass: {unresolved:?}"
        );

        let mut unresolved_missing_write = None;
        propagate_cycle_wait_formals(
            &body.summary.cycle_wait_formals,
            body.summary.cycle_wait_atomics.as_deref(),
            std::slice::from_ref(&local_arg),
            &places,
            entry_id,
            OperationId::new(1).unwrap(),
            &backed_ok,
            &[],
            &mut caller_formals,
            &mut unresolved_missing_write,
        );
        assert_eq!(
            unresolved_missing_write.map(|f| f.cause),
            Some(ProgressFailure::Unproved),
            "post-wait async backing without discharging wait cell must reject"
        );

        let backed_empty_waits = vec![AsyncBackedField {
            mutated: LockResource::local(0, vec![field(1)]),
            blocked_on: Some(Vec::new()),
        }];
        let mut unresolved_empty_waits = None;
        propagate_cycle_wait_formals(
            &body.summary.cycle_wait_formals,
            body.summary.cycle_wait_atomics.as_deref(),
            std::slice::from_ref(&local_arg),
            &places,
            entry_id,
            OperationId::new(1).unwrap(),
            &backed_empty_waits,
            &[LockResource::local(0, vec![field(2)])],
            &mut caller_formals,
            &mut unresolved_empty_waits,
        );
        assert_eq!(
            unresolved_empty_waits.map(|f| f.cause),
            Some(ProgressFailure::Unproved),
            "empty blocked_on (conditional non-blocking write) must reject"
        );
    }

#[test]
fn possible_entry_does_not_prove_an_interrupt_window_in_a_helper() {
    let no_boundary = |_: BoundaryMachineId| None;
    let mut module = fallible_then_store_module(false);
    let caller = MachineId::new(1).unwrap();
    let helper = MachineId::new(2).unwrap();
    let mut analyzer = Analyzer::new(&module, &no_boundary);
    for id in [helper, caller] {
        let body = analyzer
            .summarize_machine(id, MaskState::MayUnmasked)
            .unwrap();
        assert!(
            !body.summary.definitely_enables_interrupts,
            "an unknown incoming mask cannot stand in for an enable"
        );
    }

    let control = |id, kind| {
        Operation::unsuspended(
            OperationId::new(id).unwrap(),
            OperationResult::Unit,
            OperationKind::RegisterAccess {
                service: None,
                event: RegisterAccessEvent::InterruptControl { kind },
            },
        )
    };
    module.machines[1].blocks[0]
        .operations
        .push(control(4, AsmInterruptControlKind::Enable));
    let mut analyzer = Analyzer::new(&module, &no_boundary);
    for id in [helper, caller] {
        let body = analyzer.summarize_machine(id, MaskState::Masked).unwrap();
        assert!(body.summary.definitely_enables_interrupts);
        assert!(body.summary.unmasked_on_return);
    }
    module.machines[1].blocks[0]
        .operations
        .push(control(5, AsmInterruptControlKind::Disable));
    let mut analyzer = Analyzer::new(&module, &no_boundary);
    for id in [helper, caller] {
        let body = analyzer.summarize_machine(id, MaskState::Masked).unwrap();
        assert!(body.summary.definitely_enables_interrupts);
        assert!(body.summary.masks_on_return);
        assert!(!body.summary.unmasked_on_return);
    }
}

#[test]
fn interrupt_join_and_return_require_unanimous_evidence() {
    use MaskState::{Masked, MayUnmasked, Unmasked};
    for left in [Masked, MayUnmasked, Unmasked] {
        for right in [Masked, MayUnmasked, Unmasked] {
            let known_off = left == Masked && right == Masked;
            let known_on = left == Unmasked && right == Unmasked;
            let joined = left.join(right);
            assert_eq!(joined == Masked, known_off);
            assert_eq!(joined == Unmasked, known_on);
            assert_eq!(MaskState::on_return(known_off, known_on), joined);
        }
    }
    assert_eq!(MaskState::on_return(true, true), MayUnmasked);
    let only_disables = LockOrderSummary {
        masks_on_return: true,
        ..LockOrderSummary::default()
    };
    assert!(only_disables.has_nontrivial_summary());
}
