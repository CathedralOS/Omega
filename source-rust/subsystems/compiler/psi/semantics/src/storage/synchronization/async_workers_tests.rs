    use super::*;
    use language_core::atomic::MemoryOrdering;
    use semantic_vocabulary::{
        ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, ScalarType,
        StructuralPlaceKind, StructuralTypeId, Termination, ValueId,
    };
    use terminal_psi::{
        Block, MachineContract, Operation, OperationResult, RegisterTargetApplicability,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralPathSegment,
        StructuralPlaceDeclaration, TerminalIdentityIndex, TerminalMachineResult, ValueDeclaration,
    };

    fn non_terminating_wrapper_module(cyclic_callee: bool) -> TerminalModule {
        let entry_id = MachineId::new(1).unwrap();
        let helper_id = MachineId::new(2).unwrap();
        let state_ty = StructuralTypeId::new(1).unwrap();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));

        let shared_param = |place: PlaceId| StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type: state_ty,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        };
        let shared_arg = |place: PlaceId| StructuralArgument {
            place,
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
        };

        // Entry machine: delegates straight to `helper(&shared)`.
        let p_entry = PlaceId::new(1).unwrap();
        let b_entry = BlockId::new(1).unwrap();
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
                callee: helper_id,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: vec![shared_arg(p_entry)],
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        ));
        let mut entry_contract = MachineContract::empty(ContractId::new(1).unwrap());
        entry_contract.termination = Termination::NoGuarantee;
        entry_contract.result = TerminalMachineResult::Unit;
        entry_contract.structural_parameters = vec![shared_param(p_entry)];
        let entry_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: entry_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_entry,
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

        // Helper machine: writes field 1 before entering a spin loop loading field 2.
        // When `cyclic_callee` is true, it also calls itself, forming a call-graph cycle.
        let p_helper = PlaceId::new(2).unwrap();
        let b_start = BlockId::new(2).unwrap();
        let b_spin = BlockId::new(3).unwrap();
        let v_one = ValueId::new(1).unwrap();
        let v_loaded = ValueId::new(2).unwrap();

        let mut start_block = Block::plain(
            b_start,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(2).unwrap(),
                target: b_spin,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        );
        start_block.operations.push(Operation::unsuspended(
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
        start_block.operations.push(Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_helper,
                path: vec![field(1)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));

        let mut spin_block = Block::plain(
            b_spin,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(3).unwrap(),
                target: b_spin,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        );
        spin_block.operations.push(Operation::unsuspended(
            OperationId::new(4).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_loaded,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::AtomicAccess {
                place: p_helper,
                path: vec![field(2)],
                event: AtomicAccessEvent::Load {
                    ordering: MemoryOrdering::Receive,
                },
                resident_obligation: None,
            },
        ));
        if cyclic_callee {
            spin_block.operations.push(Operation::unsuspended(
                OperationId::new(5).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: helper_id,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: vec![shared_arg(p_helper)],
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
            ));
        }

        let mut helper_contract = MachineContract::empty(ContractId::new(2).unwrap());
        helper_contract.termination = Termination::NoGuarantee;
        helper_contract.result = TerminalMachineResult::Unit;
        helper_contract.structural_parameters = vec![shared_param(p_helper)];
        let helper_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: helper_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_helper,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_start,
            blocks: vec![start_block, spin_block],
            contract: helper_contract,
        };

        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![entry_machine, helper_machine];
        module
    }

    #[test]
    fn acyclic_non_terminating_callee_keeps_unblocked_startup_write_while_call_cycle_stays_blocked()
    {
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));
        let no_boundary = |_: BoundaryMachineId| None;

        let acyclic = non_terminating_wrapper_module(false);
        let (mutated, waits) = mutated_atomic_fields(&acyclic, &acyclic.machines[0], &no_boundary);
        assert_eq!(mutated, vec![(0, vec![field(1)], ReachState::EntryMust)]);
        assert_eq!(waits, vec![(0, vec![field(2)])]);

        let cyclic = non_terminating_wrapper_module(true);
        let (mutated, waits) = mutated_atomic_fields(&cyclic, &cyclic.machines[0], &no_boundary);
        assert_eq!(mutated, vec![(0, vec![field(1)], ReachState::WaitGated)]);
        assert_eq!(waits, vec![(0, vec![field(2)])]);
    }

    #[test]
    fn conditional_write_in_async_callback_is_not_unblocked_must_write() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));
        let entry_id = MachineId::new(1).unwrap();
        let p_entry = PlaceId::new(1).unwrap();
        let b_entry = BlockId::new(1).unwrap();
        let b_write = BlockId::new(2).unwrap();
        let b_skip = BlockId::new(3).unwrap();
        let v_cond = ValueId::new(1).unwrap();
        let v_one = ValueId::new(2).unwrap();

        let entry_block = Block::plain(
            b_entry,
            vec![ValueDeclaration {
                id: v_cond,
                scalar_type: ScalarType::Boolean,
                qualifications: Default::default(),
            }],
            Terminator::Conditional {
                condition: v_cond,
                when_true: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(1).unwrap(),
                    target: b_write,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
                when_false: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(2).unwrap(),
                    target: b_skip,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            },
        );
        let mut write_block = Block::plain(
            b_write,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(3).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        write_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_one,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ));
        write_block.operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(1)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));
        let skip_block = Block::plain(
            b_skip,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(4).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.termination = Termination::Terminates;
        contract.result = TerminalMachineResult::Unit;
        contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: p_entry,
            position: 0,
            structural_type: StructuralTypeId::new(1).unwrap(),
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
                id: p_entry,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_entry,
            blocks: vec![entry_block, write_block, skip_block],
            contract,
        };
        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![machine];
        let no_boundary = |_: BoundaryMachineId| None;
        let (mutated, waits) = mutated_atomic_fields(&module, &module.machines[0], &no_boundary);
        // Conditional write is reachable (May), never an EntryMust or WaitGated write.
        assert_eq!(mutated, vec![(0, vec![field(1)], ReachState::Conditional)]);
        assert!(waits.is_empty());
    }

    #[test]
    fn conditional_branch_with_load_or_wait_loop_stays_conditional_with_empty_waits() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));
        let entry_id = MachineId::new(1).unwrap();
        let p_entry = PlaceId::new(1).unwrap();
        let b_entry = BlockId::new(1).unwrap();
        let b_loop = BlockId::new(2).unwrap();
        let b_skip = BlockId::new(3).unwrap();
        let v_cond = ValueId::new(1).unwrap();
        let v_one = ValueId::new(2).unwrap();
        let v_loaded = ValueId::new(3).unwrap();

        let entry_block = Block::plain(
            b_entry,
            vec![ValueDeclaration {
                id: v_cond,
                scalar_type: ScalarType::Boolean,
                qualifications: Default::default(),
            }],
            Terminator::Conditional {
                condition: v_cond,
                when_true: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(1).unwrap(),
                    target: b_loop,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
                when_false: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(2).unwrap(),
                    target: b_skip,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            },
        );
        // Even a spin cycle guarded by a pre-wait conditional branch must stay
        // `Conditional` with no recorded wait fields so it cannot back a caller wait.
        let mut loop_block = Block::plain(
            b_loop,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(3).unwrap(),
                target: b_loop,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        );
        loop_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_loaded,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(2)],
                event: AtomicAccessEvent::Load {
                    ordering: MemoryOrdering::Receive,
                },
                resident_obligation: None,
            },
        ));
        loop_block.operations.push(Operation::unsuspended(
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
        loop_block.operations.push(Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(1)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));
        let skip_block = Block::plain(
            b_skip,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(4).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.termination = Termination::NoGuarantee;
        contract.result = TerminalMachineResult::Unit;
        contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: p_entry,
            position: 0,
            structural_type: StructuralTypeId::new(1).unwrap(),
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
                id: p_entry,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_entry,
            blocks: vec![entry_block, loop_block, skip_block],
            contract,
        };
        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![machine];
        let no_boundary = |_: BoundaryMachineId| None;
        let (mutated, waits) = mutated_atomic_fields(&module, &module.machines[0], &no_boundary);
        assert_eq!(mutated, vec![(0, vec![field(1)], ReachState::Conditional)]);
        assert!(waits.is_empty());
    }

    #[test]
    fn unconditionally_entered_wait_loop_records_wait_gated_mutation_and_entry_must_write() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));
        let entry_id = MachineId::new(1).unwrap();
        let p_entry = PlaceId::new(1).unwrap();
        let b_start = BlockId::new(1).unwrap();
        let b_loop = BlockId::new(2).unwrap();
        let v_one = ValueId::new(1).unwrap();
        let v_loaded = ValueId::new(2).unwrap();

        let mut start_block = Block::plain(
            b_start,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(1).unwrap(),
                target: b_loop,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        );
        start_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_one,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ));
        start_block.operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(1)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));
        let mut loop_block = Block::plain(
            b_loop,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(2).unwrap(),
                target: b_loop,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        );
        loop_block.operations.push(Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_loaded,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(2)],
                event: AtomicAccessEvent::Load {
                    ordering: MemoryOrdering::Receive,
                },
                resident_obligation: None,
            },
        ));
        loop_block.operations.push(Operation::unsuspended(
            OperationId::new(4).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(3)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.termination = Termination::NoGuarantee;
        contract.result = TerminalMachineResult::Unit;
        contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: p_entry,
            position: 0,
            structural_type: StructuralTypeId::new(1).unwrap(),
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
                id: p_entry,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_start,
            blocks: vec![start_block, loop_block],
            contract,
        };
        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![machine];
        let no_boundary = |_: BoundaryMachineId| None;
        let (mutated, waits) = mutated_atomic_fields(&module, &module.machines[0], &no_boundary);
        assert_eq!(
            mutated,
            vec![
                (0, vec![field(1)], ReachState::EntryMust),
                (0, vec![field(3)], ReachState::WaitGated),
            ]
        );
        assert_eq!(waits, vec![(0, vec![field(2)])]);
    }
