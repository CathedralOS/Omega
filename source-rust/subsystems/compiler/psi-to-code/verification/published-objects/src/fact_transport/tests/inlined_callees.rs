use super::*;

#[test]
fn inlined_callee_inventory_and_provenance_require_verified_stage04_evidence() {
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use legalized_operations::{
        LegalizedFunctionAbi, LegalizedScalarBlock, LegalizedScalarFunction,
        LegalizedScalarInstruction, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedValueDefinition, NativeCallOrigin,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use selected_instructions::{
        InlinedCalleeRecord, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionProvenance, SelectedInstructionProvenanceData, SelectedOperand,
        SelectedProgramContracts, SelectedTerminator, VirtualRegister, VirtualRegisterId,
    };
    use semantic_vocabulary::{BlockId, ClosedIntegerType, ClosedScalarType};
    use target_operations::execution_facts::ReachableCallableInvocations;
    use target_operations::{
        LegalizedScalarCall, NativeCallTarget, NativeExecutionFacts, NativeExecutionRoots,
        NativeFunctionPublication, NativePublicationFacts, TerminalPsiProvenance,
    };

    let root_machine = MachineId::new(1).unwrap();
    let middle_machine = MachineId::new(2).unwrap();
    let leaf_machine = MachineId::new(3).unwrap();
    let block_id = BlockId::new(1).unwrap();
    let call_middle_op = OperationId::new(10).unwrap();
    let call_leaf_op = OperationId::new(20).unwrap();
    let leaf_add_op = OperationId::new(30).unwrap();
    let leaf_obligation = ObligationId::new(41).unwrap();
    let leaf_digest = AcceptedObligationFactIdentity::from_bytes([0x5A; 32]);
    let leaf_lhs = ValueId::new(1).unwrap();
    let leaf_rhs = ValueId::new(2).unwrap();
    let leaf_sum = ValueId::new(3).unwrap();
    let u64_closed =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let no_effect = EffectLink {
        input: 0,
        output: 0,
    };
    let placeholder = selected_instructions::test_support::placeholder_plan(1);
    let unit_call_plan = evaluate_call_plan(
        CallingPolicy::SystemVAMD64,
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();
    let empty_call = |target_machine: MachineId| LegalizedScalarCall {
        suspension_crossing: None,
        descriptor_origins: Vec::new(),
        access_bindings: Vec::new(),
        source: NativeCallOrigin::Authored,
        target: NativeCallTarget::Machine(target_machine),
        call_plan: unit_call_plan.clone(),
        arguments: Vec::new(),
        result_placement: None,
        structural_result: None,
        claim_transfers: Vec::new(),
        requirement_obligations: Vec::new(),
        crash_continuations: Vec::new(),
    };
    let empty_return = LegalizedScalarTerminator::Return(LegalizedScalarReturn {
        edge: EdgeId::new(1).unwrap(),
        value: LegalizedScalarReturnValue::Unit,
        work: Vec::new(),
        effect: no_effect,
        ownership: Vec::new(),
    });

    let legalized_plan = LegalizedOperationPlan {
        psi: placeholder.psi,
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_canonical_bytes(
            b"inlined_test",
        ),
        work_schedule: placeholder.work_schedule,
        target: placeholder.target,
        profile: None,
        entry: root_machine,
        invariant_scalar_parameters: Default::default(),
        installation_operations: Vec::new(),
        function_abis: std::sync::Arc::from([]),
        borrowed_storage_layouts: Default::default(),
        publication: Default::default(),
        execution: None,
        proved_value_ranges: ProvedValueRanges::empty(),
        scalar_functions: vec![
            LegalizedScalarFunction {
                machine: root_machine,
                attachment: None,
                call_plan: unit_call_plan.clone(),
                entry_block: block_id,
                parameters: Vec::new(),
                blocks: vec![LegalizedScalarBlock {
                    id: block_id,
                    structural_parameters: std::sync::Arc::from([]),
                    parameters: Vec::new(),
                    instructions: vec![LegalizedScalarInstruction {
                        operation: call_middle_op,
                        result: None,
                        kind: LegalizedScalarInstructionKind::Call(empty_call(middle_machine)),
                        work: Vec::new(),
                        effect: no_effect,
                        ownership: Vec::new(),
                    }],
                    terminator: empty_return.clone(),
                }],
                structural: None,
                provenance: TerminalPsiProvenance::default(),
            },
            LegalizedScalarFunction {
                machine: middle_machine,
                attachment: None,
                call_plan: unit_call_plan.clone(),
                entry_block: block_id,
                parameters: Vec::new(),
                blocks: vec![LegalizedScalarBlock {
                    id: block_id,
                    structural_parameters: std::sync::Arc::from([]),
                    parameters: Vec::new(),
                    instructions: vec![LegalizedScalarInstruction {
                        operation: call_leaf_op,
                        result: None,
                        kind: LegalizedScalarInstructionKind::Call(empty_call(leaf_machine)),
                        work: Vec::new(),
                        effect: no_effect,
                        ownership: Vec::new(),
                    }],
                    terminator: empty_return.clone(),
                }],
                structural: None,
                provenance: TerminalPsiProvenance::default(),
            },
            LegalizedScalarFunction {
                machine: leaf_machine,
                attachment: None,
                call_plan: unit_call_plan.clone(),
                entry_block: block_id,
                parameters: Vec::new(),
                blocks: vec![LegalizedScalarBlock {
                    id: block_id,
                    structural_parameters: std::sync::Arc::from([]),
                    parameters: Vec::new(),
                    instructions: vec![LegalizedScalarInstruction {
                        operation: leaf_add_op,
                        result: Some(LegalizedValueDefinition {
                            value: leaf_sum,
                            scalar_type: u64_closed,
                            definition_site: ValueDefinitionSite::Node {
                                block: block_id,
                                node: 0,
                            },
                        }),
                        kind: LegalizedScalarInstructionKind::ExactBinary {
                            operator: LegalizedExactIntegerOperator::Add,
                            left: leaf_lhs,
                            right: leaf_rhs,
                            obligation: leaf_obligation,
                            accepted_fact: leaf_digest,
                        },
                        work: Vec::new(),
                        effect: no_effect,
                        ownership: Vec::new(),
                    }],
                    terminator: empty_return,
                }],
                structural: None,
                provenance: TerminalPsiProvenance::default(),
            },
        ],
    };

    let make_abi = |machine: MachineId| LegalizedFunctionAbi {
        ordinary_entry: None,
        machine,
        call_plan: unit_call_plan.clone(),
        entry_scalar_codecs: Vec::new(),
        scalar_parameters: Vec::new(),
        structural_parameters: Vec::new(),
        scalar: None,
        mixed_structural_scalar: None,
        assembly_return: None,
        assembly_register_versions: Vec::new(),
        assembly_hardware_entry: None,
    };
    let make_pub = |machine: MachineId| NativeFunctionPublication {
        machine,
        operation_count: 0,
        sites: Vec::new(),
        byte_literals: Vec::new(),
        call_targets: Vec::new(),
    };
    let publication = NativePublicationFacts::seal(
        vec![
            make_pub(root_machine),
            make_pub(middle_machine),
            make_pub(leaf_machine),
        ],
        Default::default(),
    )
    .unwrap();
    let empty_reach = ReachableCallableInvocations {
        roots: vec![root_machine],
        reached_machines: vec![root_machine],
        invocations: Vec::new(),
        inputs: Vec::new(),
    };
    let execution = NativeExecutionFacts::seal(
        NativeExecutionRoots {
            psi: placeholder.psi,
            optimization_unit: legalized_plan.optimization_unit,
            work_schedule: placeholder.work_schedule,
            selection: optimization_core::OptimizationSelectionIdentity::from_bytes([3u8; 32]),
            budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
            entry: root_machine,
        },
        std::sync::Arc::new(empty_reach.clone()),
        Vec::new(),
    )
    .unwrap();
    let base_contracts = SelectedProgramContracts::new(
        Default::default(),
        None,
        std::sync::Arc::from([
            make_abi(root_machine),
            make_abi(middle_machine),
            make_abi(leaf_machine),
        ]),
        publication,
        Some(execution),
    )
    .unwrap()
    .with_entry_exclusions(Vec::new(), &empty_reach);

    let env =
        register_environment::baseline_target_register_environment(placeholder.target).unwrap();
    let keys = env.selected_keys();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();
    let gp_class = add_row.operands[0].class;

    let mut inlined_add_prov =
        SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            operations: vec![call_middle_op],
            ..Default::default()
        });
    inlined_add_prov.set_inlined_machine(leaf_machine);
    inlined_add_prov.push_inlined_obligation(leaf_machine, leaf_obligation);

    let root_function = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            machine: root_machine,
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: u64_scalar(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: leaf_lhs,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: u64_scalar(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: leaf_rhs,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(2),
                    scalar_type: u64_scalar(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: leaf_sum,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(block_id),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::ExactAddI64 {
                    obligation: leaf_obligation,
                    accepted_fact: leaf_digest,
                },
                constraint: add_row.key,
                operands: vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        class: gp_class,
                        access: register_model::RegisterOperandAccess::Use,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: VirtualRegisterId(1),
                        class: gp_class,
                        access: register_model::RegisterOperandAccess::Use,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 2,
                        virtual_register: VirtualRegisterId(2),
                        class: gp_class,
                        access: register_model::RegisterOperandAccess::Def,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ],
                implicit_uses: add_row.implicit_uses.clone(),
                implicit_defs: add_row.implicit_defs.clone(),
                clobbers: add_row.clobbers.clone(),
                provenance: inlined_add_prov,
            }],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_row.key,
                    operands: Vec::new(),
                    implicit_uses: ret_row.implicit_uses.clone(),
                    implicit_defs: ret_row.implicit_defs.clone(),
                    clobbers: ret_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };

    let make_plan = |contracts: SelectedProgramContracts, functions: Vec<SelectedFunction>| {
        SelectedInstructionPlan {
            contracts: std::sync::Arc::new(contracts),
            psi: legalized_plan.psi,
            work_schedule: legalized_plan.work_schedule,
            target: legalized_plan.target,
            entry: root_machine,
            functions: functions.into(),
        }
    };

    // 1. Positive: transitive inlining (root -> middle -> leaf) accounts for both
    //    pruned internal callees, attributes exact tokens to leaf, and preserves
    //    leaf's provenance obligation.
    let valid_contracts = base_contracts.with_inlined_callees(vec![
        InlinedCalleeRecord {
            callee: middle_machine,
            caller: root_machine,
            call_operation: call_middle_op,
        },
        InlinedCalleeRecord {
            callee: leaf_machine,
            caller: middle_machine,
            call_operation: call_leaf_op,
        },
    ]);
    let valid_plan = make_plan(valid_contracts, vec![root_function.clone()]);
    let mut valid_report = FactTransportAuditReport::default();
    let verified = verify_inlined_callee_records(&legalized_plan, &valid_plan, &mut valid_report);
    assert!(valid_report.violations.is_empty());
    assert!(is_accounted_inlined_callee(
        &valid_plan,
        &verified,
        middle_machine
    ));
    assert!(is_accounted_inlined_callee(
        &valid_plan,
        &verified,
        leaf_machine
    ));
    assert!(!is_accounted_inlined_callee(
        &valid_plan,
        &verified,
        root_machine
    ));

    let definitions = OperandDefinitions::default();
    let selected_tokens = collect_selected_exact_tokens(
        &TerminalModule::declarations(),
        &legalized_plan,
        &valid_plan,
        &definitions,
        &[],
        &mut valid_report,
    );
    assert_eq!(selected_tokens.len(), 1);
    assert_eq!(selected_tokens[0].record.machine, leaf_machine);
    assert_eq!(selected_tokens[0].record.obligation, leaf_obligation);
    assert_eq!(selected_tokens[0].record.left_value, Some(leaf_lhs));
    assert_eq!(selected_tokens[0].record.right_value, Some(leaf_rhs));
    let selected_obligations = collect_selected_provenance_obligations(&valid_plan);
    assert_eq!(selected_obligations, vec![(leaf_machine, leaf_obligation)]);

    // 2. Negative: without inlining records, neither missing machine is excused.
    let bare_plan = make_plan(base_contracts.clone(), vec![root_function.clone()]);
    assert!(!is_accounted_inlined_callee(
        &bare_plan,
        &[],
        middle_machine
    ));
    assert!(!is_accounted_inlined_callee(&bare_plan, &[], leaf_machine));

    // 3. Negative: fabricated inlining record (non-existent call operation) is
    //    rejected as SilentSubstitution and cannot excuse the missing callee.
    let forged_contracts = base_contracts.with_inlined_callees(vec![InlinedCalleeRecord {
        callee: leaf_machine,
        caller: root_machine,
        call_operation: OperationId::new(999).unwrap(),
    }]);
    let forged_plan = make_plan(forged_contracts, vec![root_function.clone()]);
    let mut forged_report = FactTransportAuditReport::default();
    let forged_verified =
        verify_inlined_callee_records(&legalized_plan, &forged_plan, &mut forged_report);
    assert!(forged_verified.is_empty());
    assert_eq!(forged_report.silent_substitution_count(), 1);
    assert!(!is_accounted_inlined_callee(
        &forged_plan,
        &forged_verified,
        leaf_machine
    ));

    // 4. Negative: surviving direct call to middle_machine forbids pruning middle_machine.
    let mut calling_root = root_function.clone();
    let call_row = env.constraint(keys.call_unit[0]).unwrap();
    calling_root.blocks[0]
        .instructions
        .push(SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(middle_machine),
            },
            constraint: call_row.key,
            operands: Vec::new(),
            implicit_uses: call_row.implicit_uses.clone(),
            implicit_defs: call_row.implicit_defs.clone(),
            clobbers: call_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        });
    let still_called_plan = make_plan(
        base_contracts.with_inlined_callees(vec![InlinedCalleeRecord {
            callee: middle_machine,
            caller: root_machine,
            call_operation: call_middle_op,
        }]),
        vec![calling_root],
    );
    let mut still_called_report = FactTransportAuditReport::default();
    let still_called_edges = verify_inlined_callee_records(
        &legalized_plan,
        &still_called_plan,
        &mut still_called_report,
    );
    assert!(!is_accounted_inlined_callee(
        &still_called_plan,
        &still_called_edges,
        middle_machine
    ));

    // 5. Negative: cycle of inlining records with no surviving root is rejected.
    let cycle_edges = vec![
        (middle_machine, leaf_machine),
        (leaf_machine, middle_machine),
    ];
    assert!(!is_accounted_inlined_callee(
        &bare_plan,
        &cycle_edges,
        leaf_machine
    ));
}
