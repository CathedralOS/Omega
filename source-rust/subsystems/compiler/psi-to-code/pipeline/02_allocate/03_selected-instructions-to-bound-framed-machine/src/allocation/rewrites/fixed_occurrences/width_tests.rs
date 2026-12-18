// Unit tests pinning ActivationOwner preservation, copy-carrier width checks,
// vector-class copy selection, and sparse boundary-settlement remapping.

use super::*;
use register_model::{RegisterConstraintId, RegisterConstraintKey, RegisterOperandConstraint};
use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ValueId, WidthParameter};

#[test]
fn suspension_calls_keep_the_execution_owners_incoming_register() {
    use selected_instructions::{SelectedCallTarget, SelectedOperand, calls::private_inputs};

    let environment = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let view = private_inputs::execution_owner(environment.physical()).unwrap();
    let row = environment
        .constraint(environment.selected_keys().copy_i64)
        .unwrap();
    let owner = VirtualRegister {
        id: VirtualRegisterId(0),
        scalar_type: private_inputs::owner_pointer_type(view).unwrap(),
        class: view.class,
        origin: VirtualRegisterOrigin::ActivationOwner,
        definition_site: None,
        entry_fixed_view: Some(view.id),
    };
    let mut call = SelectedInstruction {
        id: SelectedInstructionId(1),
        kind: SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::Machine(MachineId::new(1).unwrap()),
        },
        constraint: environment.selected_keys().call_unit[0],
        operands: vec![SelectedOperand {
            operand: 0,
            virtual_register: owner.id,
            access: RegisterOperandAccess::Use,
            class: view.class,
            fixed_view: Some(view.id),
            tied_to: None,
            early_clobber: false,
        }],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: Default::default(),
    };
    let occurrences = OccurrencePlan {
        registers: vec![PreparedOccurrenceRegister {
            id: owner.id,
            source_index: 0,
            instruction_local: false,
        }],
        instructions: vec![PreparedInstruction {
            id: call.id,
            operand_start: 0,
            operand_len: 1,
        }],
        prepared_operands: vec![0],
    };
    let mut registers = vec![owner.clone()];
    let rewrite = |instruction: &mut SelectedInstruction, registers: &mut Vec<VirtualRegister>| {
        let mut next_register = 1;
        let mut next_instruction = 2;
        let copy_rows = CopyRows {
            i64_row: row,
            float64: None,
            packed128: None,
            packed256: None,
            packed512: None,
        };
        materialize(
            instruction,
            registers,
            &occurrences,
            &occurrences.instructions[0],
            copy_rows,
            &mut next_register,
            &mut next_instruction,
        )
    };
    let original = call.clone();
    let (before, after) = rewrite(&mut call, &mut registers).unwrap();
    assert!(before.is_empty() && after.is_empty());
    assert_eq!(registers, [owner]);
    assert_eq!(call, original);
    call.operands[0].fixed_view = None;
    assert_eq!(
        rewrite(&mut call, &mut registers),
        Err(FixedOccurrencesError::ConstraintMismatch)
    );
}

#[test]
fn copy_recovery_requires_a_known_supported_payload_width() {
    let row = RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: RegisterConstraintKey::instruction(0),
        operands: [RegisterOperandAccess::Use, RegisterOperandAccess::Def]
            .into_iter()
            .enumerate()
            .map(|(operand, access)| RegisterOperandConstraint {
                operand: operand as u16,
                access,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            })
            .collect(),
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
    };
    let mut register = VirtualRegister {
        id: VirtualRegisterId(0),
        scalar_type: ScalarType::Boolean,
        class: RegisterClassId(0),
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(0),
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    for bits in 1..=64 {
        register.scalar_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
        assert!(admit_copy(&row, &register).is_ok());
    }
    let symbolic = IntegerType::parameterized(
        IntegerSign::Unsigned,
        WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
        },
    );
    for integer in [
        symbolic,
        IntegerType::new(IntegerSign::Unsigned, 65).unwrap(),
    ] {
        register.scalar_type = ScalarType::Integer(integer);
        assert!(matches!(
            admit_copy(&row, &register),
            Err(FixedOccurrencesError::UnsupportedCarrier)
        ));
    }
    let is_i64 =
        crate::allocation::fixed_view_copy_recovery::fixed_view_copy::compute::apply::is_i64;
    assert!(!is_i64(ScalarType::Integer(symbolic)));
    assert!(is_i64(ScalarType::Integer(
        IntegerType::new(IntegerSign::Signed, 64).unwrap()
    )));
    assert!(is_i64(ScalarType::Integer(
        IntegerType::address(64).unwrap()
    )));

    let u128_reg = VirtualRegister {
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap()),
        ..register.clone()
    };
    assert_eq!(
        admit_copy_kind(SelectedInstructionKind::CopyFloat64, &row, &u128_reg),
        Err(FixedOccurrencesError::UnsupportedCarrier)
    );
    assert!(admit_copy_kind(SelectedInstructionKind::PackedCopy128Reg, &row, &u128_reg).is_ok());
    let f64_reg = VirtualRegister {
        scalar_type: ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64),
        ..register
    };
    assert_eq!(
        admit_copy_kind(SelectedInstructionKind::PackedCopy128Reg, &row, &f64_reg),
        Err(FixedOccurrencesError::UnsupportedCarrier)
    );
}

#[test]
fn shared_vector128_class_splits_128bit_abi_transport_with_packed_copy_not_float64() {
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId,
        SelectedBlockOrigin, SelectedCallTarget, SelectedFunctionContracts, SelectedOperand,
        SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId, IeeeFloatFormat, OperationId, PlaceId};

    for (native_target, vec_views, flt_views, gpr_views) in [
        (
            target::NativeTarget::linux_x64(),
            ["xmm0", "xmm1"],
            ["xmm2", "xmm3"],
            ["rdi", "rsi"],
        ),
        (
            target::NativeTarget::linux_arm64(),
            ["q0", "q1"],
            ["d2", "d3"],
            ["x0", "x1"],
        ),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(native_target).unwrap();
        let keys = environment.selected_keys();
        let copy_rows = CopyRows {
            i64_row: environment.constraint(keys.copy_i64).unwrap(),
            float64: keys.copy_float64.and_then(|k| environment.constraint(k)),
            packed128: keys
                .packed_copy_128_reg
                .and_then(|k| environment.constraint(k)),
            packed256: keys
                .packed_copy_256_reg
                .and_then(|k| environment.constraint(k)),
            packed512: keys
                .packed_copy_512_reg
                .and_then(|key| environment.constraint(key)),
        };
        let p128_class = copy_rows.packed128.unwrap().operands[0].class;
        let f64_class = copy_rows.float64.unwrap().operands[0].class;
        let gpr_class = copy_rows.i64_row.operands[0].class;

        let view = |name: &str| environment.physical().model().view_named(name).unwrap().id;
        let vec_reg = VirtualRegisterId(0);
        let flt_reg = VirtualRegisterId(1);
        let gpr_reg = VirtualRegisterId(2);
        let scratch_reg = VirtualRegisterId(3);

        let load_frame_key = keys.packed_load_128_frame.unwrap();
        let load_frame_row = environment.constraint(load_frame_key).unwrap();
        let mut load_operands: Vec<SelectedOperand> = load_frame_row
            .operands
            .iter()
            .enumerate()
            .map(|(idx, op)| SelectedOperand {
                operand: op.operand,
                virtual_register: if idx == 0 { vec_reg } else { scratch_reg },
                access: op.access,
                class: op.class,
                fixed_view: if idx == 1 {
                    Some(view(gpr_views[0]))
                } else {
                    None
                },
                tied_to: op.tied_to,
                early_clobber: op.early_clobber,
            })
            .collect();
        if load_operands.len() > 1 {
            // Confirm `InstructionScratch` operand 1 stays untouched even if constrained.
            load_operands[1].fixed_view = Some(view(gpr_views[0]));
        }

        let call_key = keys.call_unit[0];
        let call_op = |id: u32, reg: VirtualRegisterId, class, fixed: &str| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Machine(MachineId::new(2).unwrap()),
            },
            constraint: call_key,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: reg,
                access: RegisterOperandAccess::Use,
                class,
                fixed_view: Some(view(fixed)),
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: Default::default(),
        };

        let instructions = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::PackedLoad128Frame {
                    slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
                        register: vec_reg,
                    }),
                    byte_offset: 0,
                },
                constraint: load_frame_key,
                operands: load_operands,
                implicit_uses: load_frame_row.implicit_uses.clone(),
                implicit_defs: load_frame_row.implicit_defs.clone(),
                clobbers: load_frame_row.clobbers.clone(),
                provenance: Default::default(),
            },
            call_op(1, vec_reg, p128_class, vec_views[0]),
            call_op(2, vec_reg, p128_class, vec_views[1]),
            call_op(3, flt_reg, f64_class, flt_views[0]),
            call_op(4, flt_reg, f64_class, flt_views[1]),
            call_op(5, gpr_reg, gpr_class, gpr_views[0]),
            call_op(6, gpr_reg, gpr_class, gpr_views[1]),
        ];
        let ret_row = environment.constraint(keys.return_unit).unwrap();
        let terminator = SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: keys.return_unit,
            operands: vec![],
            implicit_uses: ret_row.implicit_uses.clone(),
            implicit_defs: ret_row.implicit_defs.clone(),
            clobbers: ret_row.clobbers.clone(),
            provenance: Default::default(),
        };

        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: vec![],
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vec![
                    VirtualRegister {
                        id: vec_reg,
                        scalar_type: ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 128).unwrap(),
                        ),
                        class: p128_class,
                        origin: VirtualRegisterOrigin::AbiTransport {
                            instruction: SelectedInstructionId(0),
                            place: PlaceId::new(10).unwrap(),
                            byte_offset: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: flt_reg,
                        scalar_type: ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
                        class: f64_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(0),
                            source_value: ValueId::new(1).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: gpr_reg,
                        scalar_type: ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                        ),
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(0),
                            source_value: ValueId::new(2).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: scratch_reg,
                        scalar_type: ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                        ),
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(0),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Operation {
                    source: BlockId::new(1).unwrap(),
                    operation: OperationId::new(1).unwrap(),
                },
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: terminator,
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };

        let updated = rewrite_function(&function, copy_rows, 7)
            .expect("fixed occurrences rewrite must not return UnsupportedCarrier")
            .expect("fixed occurrences should split multi-use fixed operands");
        let kinds: Vec<SelectedInstructionKind> = updated.blocks[0]
            .instructions
            .iter()
            .map(|inst| inst.kind)
            .collect();
        assert_eq!(
            kinds
                .iter()
                .filter(|k| matches!(k, SelectedInstructionKind::PackedCopy128Reg))
                .count(),
            2,
            "128-bit vector fixed occurrences must split with PackedCopy128Reg on {native_target:?}: {kinds:?}"
        );
        assert_eq!(
            kinds
                .iter()
                .filter(|k| matches!(k, SelectedInstructionKind::CopyFloat64))
                .count(),
            2,
            "64-bit float fixed occurrences must split with CopyFloat64 on {native_target:?}: {kinds:?}"
        );
        assert_eq!(
            kinds
                .iter()
                .filter(|k| matches!(k, SelectedInstructionKind::CopyI64))
                .count(),
            2,
            "64-bit scalar fixed occurrences must split with CopyI64 on {native_target:?}: {kinds:?}"
        );
        // InstructionScratch operand 1 on PackedLoad128Frame must remain unsplit.
        assert_eq!(
            updated.blocks[0].instructions[0].operands[1].virtual_register,
            scratch_reg
        );
    }
}

#[test]
fn sparse_registers_and_block_settlements_remap_accurately() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBoundarySettlement,
        SelectedBoundarySettlementPayload, SelectedCallTarget, SelectedFunctionContracts,
        SelectedOperand, SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, BoundaryMachineId, EdgeId, OperationId};

    let environment = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let keys = environment.selected_keys();
    let copy_rows = CopyRows {
        i64_row: environment.constraint(keys.copy_i64).unwrap(),
        float64: keys.copy_float64.and_then(|k| environment.constraint(k)),
        packed128: keys
            .packed_copy_128_reg
            .and_then(|k| environment.constraint(k)),
        packed256: keys
            .packed_copy_256_reg
            .and_then(|k| environment.constraint(k)),
        packed512: keys
            .packed_copy_512_reg
            .and_then(|key| environment.constraint(key)),
    };
    let gpr_class = copy_rows.i64_row.operands[0].class;
    let view = |name: &str| environment.physical().model().view_named(name).unwrap().id;
    let sparse_reg = VirtualRegisterId(10_000);
    let call_key = keys.call_unit[0];
    let make_call = |id: u32, fixed: &str| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::Machine(MachineId::new(2).unwrap()),
        },
        constraint: call_key,
        operands: vec![SelectedOperand {
            operand: 0,
            virtual_register: sparse_reg,
            access: RegisterOperandAccess::Use,
            class: gpr_class,
            fixed_view: Some(view(fixed)),
            tied_to: None,
            early_clobber: false,
        }],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: Default::default(),
    };
    let ret_row = environment.constraint(keys.return_unit).unwrap();
    let make_ret = |id: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::ReturnUnit,
        constraint: keys.return_unit,
        operands: vec![],
        implicit_uses: ret_row.implicit_uses.clone(),
        implicit_defs: ret_row.implicit_defs.clone(),
        clobbers: ret_row.clobbers.clone(),
        provenance: Default::default(),
    };
    let make_settlement =
        |block: SelectedBlockId, instruction_index: u32| SelectedBoundarySettlement {
            block,
            instruction_index,
            settlement: SelectedBoundarySettlementPayload::HostedWriteByteI32 {
                operation: OperationId::new(1).unwrap(),
                boundary: BoundaryMachineId::new(1).unwrap(),
                source: ValueId::new(1).unwrap(),
                execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                    target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32,
                ),
            },
        };

    let rewritten_block = SelectedBlockId(7);
    let untouched_block = SelectedBlockId(11);
    let build_function = |settlements: Vec<SelectedBoundarySettlement>| SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: vec![],
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: settlements,
            virtual_registers: vec![VirtualRegister {
                id: sparse_reg,
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            }],
        }),
        entry_block: rewritten_block,
        blocks: vec![
            SelectedBlock {
                id: rewritten_block,
                origin: SelectedBlockOrigin::Operation {
                    source: BlockId::new(1).unwrap(),
                    operation: OperationId::new(1).unwrap(),
                },
                instructions: vec![make_call(1, "rdi"), make_call(2, "rsi")],
                terminator: SelectedTerminator::Return {
                    instruction: make_ret(3),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            },
            SelectedBlock {
                id: untouched_block,
                origin: SelectedBlockOrigin::Operation {
                    source: BlockId::new(2).unwrap(),
                    operation: OperationId::new(2).unwrap(),
                },
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: make_ret(4),
                    psi_return_edge: EdgeId::new(2).unwrap(),
                },
            },
        ]
        .into(),
    };

    let valid = build_function(vec![
        make_settlement(rewritten_block, 1),
        make_settlement(rewritten_block, 2),
        make_settlement(untouched_block, 0),
    ]);
    let updated = rewrite_function(&valid, copy_rows, 2)
        .expect("sparse register rewrite must succeed")
        .expect("multi-use fixed sparse register must split");
    assert_eq!(updated.blocks[0].instructions.len(), 4);
    assert_eq!(updated.boundary_settlements[0].instruction_index, 2);
    assert_eq!(updated.boundary_settlements[1].instruction_index, 4);
    assert_eq!(updated.boundary_settlements[2].instruction_index, 0);

    let out_of_range = build_function(vec![make_settlement(untouched_block, 1)]);
    assert_eq!(
        rewrite_function(&out_of_range, copy_rows, 2),
        Err(FixedOccurrencesError::SourceMismatch)
    );
}
