// Unit tests for shared-parameter dissolution and address promotion.

use super::*;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedFunctionContracts, SelectedInstruction,
    SelectedLocalStorageSlot, SelectedStructuralBinding, SelectedSuccessor, SelectedSuccessorRole,
    SelectedTerminator,
};
use semantic_vocabulary::{EdgeId, MachineId, ValueId};
use std::sync::Arc;
use target::NativeTarget;
use target_vocabulary::TerminalPsiProvenance;

fn test_env() -> (
    register_environment::ValidatedTargetRegisterEnvironment,
    SelectedConstraintKeys,
    register_model::RegisterClassId,
    register_model::RegisterViewId,
) {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .expect("windows_x64 register environment");
    let constraints = env.selected_keys();
    let gp_class = crate::instruction_selection::selection::constraints::row(
        env.constraints(),
        constraints.copy_i64,
    )
    .expect("copy_i64 row")
    .operands[0]
        .class;
    let entry_view = register_model::RegisterViewId(0);
    (env, constraints, gp_class, entry_view)
}

fn ptr_scalar() -> ScalarType {
    ScalarType::Integer(IntegerType::address(64).expect("64-bit address"))
}

fn param_decl(
    place: PlaceId,
    structural_type: StructuralTypeId,
    access: StructuralAccess,
) -> StructuralParameterDeclaration {
    StructuralParameterDeclaration {
        place,
        position: 0,
        structural_type,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        access,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }
}

fn jump_term(
    id: u32,
    target: SelectedBlockId,
    source_target: BlockId,
    edge: EdgeId,
    structural_bindings: Vec<SelectedStructuralBinding>,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> SelectedTerminator {
    SelectedTerminator::Jump {
        instruction: crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(id),
            SelectedInstructionKind::Jump,
            constraints.jump,
            &[],
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .expect("jump"),
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(edge),
            block: target,
            source_target,
            bindings: Vec::new(),
            structural_bindings,
            structural_case: None,
            work: Vec::new(),
        },
    }
}

fn branch_term(
    id: u32,
    when_nonzero: SelectedSuccessor,
    when_zero: SelectedSuccessor,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> SelectedTerminator {
    SelectedTerminator::ConditionalBranch {
        instruction: crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(id),
            SelectedInstructionKind::ConditionalBranchNonZero,
            constraints.conditional_branch,
            &[],
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .expect("branch"),
        when_nonzero,
        when_zero,
    }
}

fn ret_void_term(
    id: u32,
    psi_return_edge: EdgeId,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> SelectedTerminator {
    SelectedTerminator::Return {
        instruction: crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(id),
            SelectedInstructionKind::ReturnUnit,
            constraints.return_unit,
            &[],
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .expect("return unit"),
        psi_return_edge,
    }
}

fn addr_binding(
    parameter: PlaceId,
    argument_place: PlaceId,
    pointer: VirtualRegisterId,
    destination: LocalStorageSlotId,
) -> SelectedStructuralBinding {
    SelectedStructuralBinding {
        semantic: operation_operands::values::AbstractStructuralBinding {
            parameter,
            argument: terminal_psi::StructuralArgument::whole(
                argument_place,
                StructuralAccess::MutableBorrow,
            ),
        },
        transport: SelectedStructuralTransport::Address {
            base: SelectedAddressBase::Register(pointer),
            byte_offset: 0,
            byte_count: 1024,
            destination,
        },
        source_indices: Vec::new(),
    }
}

fn whole_binding(
    parameter: PlaceId,
    argument_place: PlaceId,
    argument: VirtualRegisterId,
    destination: LocalStorageSlotId,
    access: StructuralAccess,
    byte_size: u32,
) -> SelectedStructuralBinding {
    SelectedStructuralBinding {
        semantic: operation_operands::values::AbstractStructuralBinding {
            parameter,
            argument: terminal_psi::StructuralArgument::whole(argument_place, access),
        },
        transport: SelectedStructuralTransport::WholeValue {
            argument,
            source_byte_offset: 0,
            destination,
            byte_size,
            alignment: 8,
        },
        source_indices: Vec::new(),
    }
}

fn build_cyclic_address_function(
    conflicting_external: bool,
) -> (
    SelectedFunction,
    SelectedConstraintKeys,
    register_environment::ValidatedTargetRegisterEnvironment,
    LocalStorageSlotId,
    LocalStorageSlotId,
) {
    let (env, constraints, gp_class, entry_view) = test_env();
    let catalog = env.constraints();
    let frame_key = constraints.frame_address.expect("frame_address");
    let load_key = constraints.load64.expect("load64");

    let b0 = BlockId::new(1).unwrap();
    let b1 = BlockId::new(2).unwrap();
    let b2 = BlockId::new(3).unwrap();
    let b3 = BlockId::new(4).unwrap();
    let p_in_a = PlaceId::new(10).unwrap();
    let p_in_b = PlaceId::new(11).unwrap();
    let p1 = PlaceId::new(12).unwrap();
    let p2 = PlaceId::new(13).unwrap();
    let st = StructuralTypeId::new(1).unwrap();
    let s1 = LocalStorageSlotId::StructuralBlockParameter {
        block: b1,
        place: p1,
    };
    let s2 = LocalStorageSlotId::StructuralBlockParameter {
        block: b2,
        place: p2,
    };

    // Virtual registers:
    // 0: r_in_a (entry fixed ABI param)
    // 1: r_cond (entry scalar cond)
    // 2: r_in_b (second entry param, used when conflicting_external)
    // 3: r_addr1 (FrameAddress s1)
    // 4: r_ref1  (Load64 s1)
    // 5: r_use1  (Load64(0, r_ref1))
    // 6: r_addr2 (FrameAddress s2)
    // 7: r_ref2  (Load64 s2)
    // 8: r_use2  (Load64(0, r_ref2))
    let virtual_registers = vec![
        VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: p_in_a,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: Some(entry_view),
        },
        VirtualRegister {
            id: VirtualRegisterId(1),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(2),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: p_in_b,
                parameter_index: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(3),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(1),
                place: p1,
                byte_offset: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(4),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(2),
                place: p1,
                byte_offset: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(5),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(3),
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(6),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(5),
                place: p2,
                byte_offset: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(7),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(6),
                place: p2,
                byte_offset: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(8),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(7),
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let e01 = EdgeId::new(1).unwrap();
    let e02 = EdgeId::new(2).unwrap();
    let e12 = EdgeId::new(3).unwrap();
    let e21 = EdgeId::new(4).unwrap();
    let e23 = EdgeId::new(5).unwrap();
    let e_ret = EdgeId::new(6).unwrap();

    let b0_term = if conflicting_external {
        branch_term(
            0,
            SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(e01),
                block: SelectedBlockId(1),
                source_target: b1,
                bindings: Vec::new(),
                structural_bindings: vec![addr_binding(p1, p_in_a, VirtualRegisterId(0), s1)],
                structural_case: None,
                work: Vec::new(),
            },
            SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(e02),
                block: SelectedBlockId(2),
                source_target: b2,
                bindings: Vec::new(),
                structural_bindings: vec![addr_binding(p2, p_in_b, VirtualRegisterId(2), s2)],
                structural_case: None,
                work: Vec::new(),
            },
            &constraints,
            catalog,
        )
    } else {
        jump_term(
            0,
            SelectedBlockId(1),
            b1,
            e01,
            vec![addr_binding(p1, p_in_a, VirtualRegisterId(0), s1)],
            &constraints,
            catalog,
        )
    };

    let make_inst = |id, kind, key, regs: &[VirtualRegisterId]| -> SelectedInstruction {
        crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(id),
            kind,
            key,
            regs,
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .expect("instruction")
    };

    let block0 = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(b0),
        instructions: Vec::new(),
        terminator: b0_term,
    };
    let block1 = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(b1),
        instructions: vec![
            make_inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s1).into(),
                    byte_offset: 0,
                },
                frame_key,
                &[VirtualRegisterId(3)],
            ),
            make_inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load_key,
                &[VirtualRegisterId(3), VirtualRegisterId(4)],
            ),
            make_inst(
                3,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load_key,
                &[VirtualRegisterId(4), VirtualRegisterId(5)],
            ),
        ],
        terminator: jump_term(
            4,
            SelectedBlockId(2),
            b2,
            e12,
            vec![addr_binding(p2, p1, VirtualRegisterId(4), s2)],
            &constraints,
            catalog,
        ),
    };
    let block2 = SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(b2),
        instructions: vec![
            make_inst(
                5,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s2).into(),
                    byte_offset: 0,
                },
                frame_key,
                &[VirtualRegisterId(6)],
            ),
            make_inst(
                6,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load_key,
                &[VirtualRegisterId(6), VirtualRegisterId(7)],
            ),
            make_inst(
                7,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load_key,
                &[VirtualRegisterId(7), VirtualRegisterId(8)],
            ),
        ],
        terminator: branch_term(
            8,
            SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(e21),
                block: SelectedBlockId(1),
                source_target: b1,
                bindings: Vec::new(),
                structural_bindings: vec![addr_binding(p1, p2, VirtualRegisterId(7), s1)],
                structural_case: None,
                work: Vec::new(),
            },
            SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(e23),
                block: SelectedBlockId(3),
                source_target: b3,
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            &constraints,
            catalog,
        ),
    };
    let block3 = SelectedBlock {
        id: SelectedBlockId(3),
        origin: SelectedBlockOrigin::Source(b3),
        instructions: Vec::new(),
        terminator: ret_void_term(9, e_ret, &constraints, catalog),
    };

    let function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: std::sync::Arc::from([]),
                edges: std::sync::Arc::from([e01, e02, e12, e21, e23, e_ret]),
            },
            structural: None,
            structural_block_parameters: vec![
                (
                    b1,
                    Arc::from(vec![param_decl(p1, st, StructuralAccess::MutableBorrow)]),
                ),
                (
                    b2,
                    Arc::from(vec![param_decl(p2, st, StructuralAccess::MutableBorrow)]),
                ),
            ],
            local_storage_slots: vec![
                SelectedLocalStorageSlot {
                    id: s1,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(s1),
                },
                SelectedLocalStorageSlot {
                    id: s2,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(s2),
                },
            ],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: vec![
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(1),
                    origin: SelectedMemoryAccessOrigin::Block(b1),
                    place: p1,
                    byte_offset: 0,
                    byte_count: 8,
                    role: SelectedMemoryAccessRole::AddressLocal { slot: s1 },
                },
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(2),
                    origin: SelectedMemoryAccessOrigin::Block(b1),
                    place: p1,
                    byte_offset: 0,
                    byte_count: 8,
                    role: SelectedMemoryAccessRole::ReadPlace,
                },
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(5),
                    origin: SelectedMemoryAccessOrigin::Block(b2),
                    place: p2,
                    byte_offset: 0,
                    byte_count: 8,
                    role: SelectedMemoryAccessRole::AddressLocal { slot: s2 },
                },
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(6),
                    origin: SelectedMemoryAccessOrigin::Block(b2),
                    place: p2,
                    byte_offset: 0,
                    byte_count: 8,
                    role: SelectedMemoryAccessRole::ReadPlace,
                },
            ],
            boundary_settlements: Vec::new(),
            virtual_registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![block0, block1, block2, block3].into(),
    };
    (function, constraints, env, s1, s2)
}

#[test]
fn promotes_cyclic_address_block_parameters_to_unpinned_entry_register() {
    let (mut function, constraints, env, _s1, _s2) = build_cyclic_address_function(false);
    let dissolved = share(
        0,
        &mut function,
        &mut [],
        &[],
        &constraints,
        env.constraints(),
    )
    .expect("share succeeds");
    drop_copies(&mut function, dissolved, None);

    // Both per-block Address slots must be completely eliminated.
    assert!(function.local_storage_slots.is_empty());

    // Entry block must contain one unpinned CopyI64 from the fixed entry parameter.
    assert_eq!(function.blocks[0].instructions.len(), 1);
    let entry_copy = &function.blocks[0].instructions[0];
    assert!(matches!(entry_copy.kind, SelectedInstructionKind::CopyI64));
    let promoted_register = entry_copy.operands[1].virtual_register;
    assert!(
        function.virtual_registers[promoted_register.0 as usize]
            .entry_fixed_view
            .is_none()
    );

    // Blocks B1 and B2 must only retain their user Load64, both reading `promoted_reg`.
    assert_eq!(function.blocks[1].instructions.len(), 1);
    assert_eq!(
        function.blocks[1].instructions[0].operands[0].virtual_register,
        promoted_register
    );
    assert_eq!(function.blocks[2].instructions.len(), 1);
    assert_eq!(
        function.blocks[2].instructions[0].operands[0].virtual_register,
        promoted_register
    );

    // All incoming structural Address bindings must be cleared to Unused.
    for block in &function.blocks {
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &succ.structural_bindings {
                assert!(matches!(
                    binding.transport,
                    SelectedStructuralTransport::Unused
                ));
            }
        }
    }
}

#[test]
fn address_promotion_rewrites_pending_edge_loads_before_compaction() {
    let (mut function, constraints, environment, ..) = build_cyclic_address_function(false);
    // Both blocks dominate the exit. Delay their user loads until the exit
    // edge, on either side of the transfer snapshot.
    let mut work = vec![EdgeWork {
        edge: EdgeId::new(5).unwrap(),
        wide_case_payload: false,
        preparation: vec![function.blocks[1].instructions.pop().unwrap()],
        cleanup: vec![function.blocks[2].instructions.pop().unwrap()],
    }];
    let dissolved = share(
        0,
        &mut function,
        &mut work,
        &[],
        &constraints,
        environment.constraints(),
    )
    .unwrap();
    assert!(function.local_storage_slots.is_empty());
    crate::instruction_selection::selection::edge_transfers::prepare(
        0,
        &mut function,
        &constraints,
        &environment,
        &mut work,
        false,
        target::X86FeatureSet::EMPTY,
    )
    .unwrap();

    // The new entry copy must not reuse the ID of an existing instruction.
    let mut ids: Vec<_> = function
        .instructions_and_terminators()
        .map(|row| row.id)
        .collect();
    ids.sort_unstable();
    drop_copies(&mut function, dissolved, None);
    assert!(ids.windows(2).all(|pair| pair[0] != pair[1]));
    let promoted = function.blocks[0].instructions[0].operands[1].virtual_register;
    let bridge = function.blocks.last().unwrap();
    assert_eq!(bridge.instructions.len(), 2);
    for load in &bridge.instructions {
        assert_eq!(load.operands[0].virtual_register, promoted);
    }
}

#[test]
fn refuses_conflicting_external_sources_for_cyclic_address_parameters() {
    let (mut function, constraints, env, s1, s2) = build_cyclic_address_function(true);
    let dissolved = share(
        0,
        &mut function,
        &mut [],
        &[],
        &constraints,
        env.constraints(),
    )
    .expect("share succeeds");
    drop_copies(&mut function, dissolved, None);

    // Neither slot may be promoted or merged when two distinct external pointers enter.
    assert_eq!(function.local_storage_slots.len(), 2);
    assert!(function.local_storage_slots.iter().any(|s| s.id == s1));
    assert!(function.local_storage_slots.iter().any(|s| s.id == s2));
    assert!(function.blocks[0].instructions.is_empty());
    assert_eq!(function.blocks[1].instructions.len(), 3);
    assert_eq!(function.blocks[2].instructions.len(), 3);
}

#[test]
fn shares_cyclic_whole_value_views_into_one_slot_and_clears_self_copies() {
    check_whole_value_cycle(StructuralAccess::SharedBorrow, 16);
}

#[test]
fn dissolves_a_bulk_copy_before_sharing_the_owned_backedge() {
    check_whole_value_cycle(StructuralAccess::Owned, 96);
}

fn check_whole_value_cycle(access: StructuralAccess, byte_size: u32) {
    let (env, constraints, gp_class, _entry_view) = test_env();
    let catalog = env.constraints();
    let frame_key = constraints.frame_address.expect("frame_address");
    let load_key = constraints.load64.expect("load64");

    let b0 = BlockId::new(1).unwrap();
    let b1 = BlockId::new(2).unwrap();
    let b2 = BlockId::new(3).unwrap();
    let b3 = BlockId::new(4).unwrap();
    let p_in = PlaceId::new(10).unwrap();
    let p1 = PlaceId::new(11).unwrap();
    let p2 = PlaceId::new(12).unwrap();
    let st = StructuralTypeId::new(2).unwrap();
    let s1 = LocalStorageSlotId::StructuralBlockParameter {
        block: b1,
        place: p1,
    };
    let s2 = LocalStorageSlotId::StructuralBlockParameter {
        block: b2,
        place: p2,
    };

    let virtual_registers = vec![
        VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: p_in,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(1),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(1),
                place: p1,
                byte_offset: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(2),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(3),
                place: p2,
                byte_offset: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(3),
            scalar_type: ptr_scalar(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(4),
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let e01 = EdgeId::new(1).unwrap();
    let e12 = EdgeId::new(2).unwrap();
    let e21 = EdgeId::new(3).unwrap();
    let e23 = EdgeId::new(4).unwrap();
    let e_ret = EdgeId::new(5).unwrap();

    let make_inst = |id, kind, key, regs: &[VirtualRegisterId]| -> SelectedInstruction {
        crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(id),
            kind,
            key,
            regs,
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .expect("instruction")
    };

    let mut function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: std::sync::Arc::from([]),
                edges: std::sync::Arc::from([e01, e12, e21, e23, e_ret]),
            },
            structural: None,
            structural_block_parameters: vec![
                (b1, Arc::from(vec![param_decl(p1, st, access)])),
                (b2, Arc::from(vec![param_decl(p2, st, access)])),
            ],
            local_storage_slots: vec![
                SelectedLocalStorageSlot {
                    id: s1,
                    byte_size,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(s1),
                },
                SelectedLocalStorageSlot {
                    id: s2,
                    byte_size,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(s2),
                },
            ],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: vec![
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(1),
                    origin: SelectedMemoryAccessOrigin::Block(b1),
                    place: p1,
                    byte_offset: 0,
                    byte_count: byte_size,
                    role: SelectedMemoryAccessRole::AddressLocal { slot: s1 },
                },
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(3),
                    origin: SelectedMemoryAccessOrigin::Block(b2),
                    place: p2,
                    byte_offset: 0,
                    byte_count: byte_size,
                    role: SelectedMemoryAccessRole::AddressLocal { slot: s2 },
                },
            ],
            boundary_settlements: Vec::new(),
            virtual_registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(b0),
                instructions: Vec::new(),
                terminator: jump_term(
                    0,
                    SelectedBlockId(1),
                    b1,
                    e01,
                    vec![whole_binding(
                        p1,
                        p_in,
                        VirtualRegisterId(0),
                        s1,
                        access,
                        byte_size,
                    )],
                    &constraints,
                    catalog,
                ),
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(b1),
                instructions: vec![make_inst(
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(s1).into(),
                        byte_offset: 0,
                    },
                    frame_key,
                    &[VirtualRegisterId(1)],
                )],
                terminator: jump_term(
                    2,
                    SelectedBlockId(2),
                    b2,
                    e12,
                    vec![whole_binding(
                        p2,
                        p1,
                        VirtualRegisterId(1),
                        s2,
                        access,
                        byte_size,
                    )],
                    &constraints,
                    catalog,
                ),
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(b2),
                instructions: vec![
                    make_inst(
                        3,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(s2).into(),
                            byte_offset: 0,
                        },
                        frame_key,
                        &[VirtualRegisterId(2)],
                    ),
                    make_inst(
                        4,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        load_key,
                        &[VirtualRegisterId(2), VirtualRegisterId(3)],
                    ),
                ],
                terminator: branch_term(
                    5,
                    SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(e21),
                        block: SelectedBlockId(1),
                        source_target: b1,
                        bindings: Vec::new(),
                        structural_bindings: vec![whole_binding(
                            p1,
                            p2,
                            VirtualRegisterId(2),
                            s1,
                            access,
                            byte_size,
                        )],
                        structural_case: None,
                        work: Vec::new(),
                    },
                    SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(e23),
                        block: SelectedBlockId(3),
                        source_target: b3,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    &constraints,
                    catalog,
                ),
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(b3),
                instructions: Vec::new(),
                terminator: ret_void_term(6, e_ret, &constraints, catalog),
            },
        ]
        .into(),
    };

    let mut copies = Vec::new();
    if access == StructuralAccess::Owned {
        // Forward the backedge through a fresh owned slot as leaf_copy does.
        let operation = OperationId::new(1).unwrap();
        let place = PlaceId::new(13).unwrap();
        let slot = LocalStorageSlotId::Structural { operation, place };
        let source = VirtualRegisterId(2);
        let destination = VirtualRegisterId(4);
        let length = VirtualRegisterId(5);
        let contracts = Arc::make_mut(&mut function.contracts);
        contracts
            .local_storage_slots
            .push(SelectedLocalStorageSlot {
                id: slot,
                byte_size,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            });
        for (id, instruction) in [(destination, 7), (length, 8)] {
            contracts.virtual_registers.push(VirtualRegister {
                id,
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(instruction),
                    place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }
        let copy_key = constraints.copy_bytes.expect("bulk copy");
        let operands = crate::instruction_selection::selection::extent_copy::bulk_operands(
            SelectedInstructionId(9),
            [source, destination, length],
            copy_key,
            catalog,
            &mut contracts.virtual_registers,
        )
        .unwrap();
        let block = &mut function.blocks[2];
        block.instructions.extend([
            make_inst(
                7,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot).into(),
                    byte_offset: 0,
                },
                frame_key,
                &[destination],
            ),
            make_inst(
                8,
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                        IntegerValue::Unsigned(byte_size.into()),
                    )
                    .expect("selected immediate fits 64 bits"),
                },
                constraints.materialize_i64,
                &[length],
            ),
            make_inst(9, SelectedInstructionKind::CopyBytes, copy_key, &operands),
        ]);
        terminator_successors_mut(&mut block.terminator)[0].structural_bindings[0] =
            whole_binding(p1, place, destination, s1, access, byte_size);
        for (instruction, role) in [
            (7, SelectedMemoryAccessRole::AddressLocal { slot }),
            (9, SelectedMemoryAccessRole::WritePlace),
        ] {
            contracts.memory_accesses.push(SelectedMemoryAccess {
                instruction: SelectedInstructionId(instruction),
                origin: SelectedMemoryAccessOrigin::Operation(operation),
                place,
                byte_offset: 0,
                byte_count: byte_size,
                role,
            });
        }
        copies.push(OwnedCopy {
            operation,
            slot,
            place,
            source,
            instructions: 8..10,
        });

        // A partial extent, an independently live count or a later write
        // must keep the private storage and the actual transfer.
        let rejects = |mut changed: SelectedFunction, work: &mut [EdgeWork]| {
            let dissolved = share(0, &mut changed, work, &copies, &constraints, catalog).unwrap();
            assert!(dissolved.operations.is_empty());
            assert!(
                changed
                    .local_storage_slots
                    .iter()
                    .any(|local| local.id == slot)
            );
        };
        let mut partial = function.clone();
        partial.blocks[2].instructions[3].kind = SelectedInstructionKind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                IntegerValue::Unsigned(u128::from(byte_size - 1)),
            )
            .expect("selected immediate fits 64 bits"),
        };
        rejects(partial, &mut []);
        let mut wrong_destination = function.clone();
        wrong_destination.blocks[2].instructions[4].operands[1].virtual_register = source;
        rejects(wrong_destination, &mut []);
        let mut live = function.clone();
        live.blocks[2].instructions.push(make_inst(
            10,
            SelectedInstructionKind::CopyI64,
            constraints.copy_i64,
            &[length, VirtualRegisterId(3)],
        ));
        rejects(live, &mut []);
        let mut escaped = function.clone();
        escaped.blocks[2].instructions.push(make_inst(
            10,
            SelectedInstructionKind::CopyI64,
            constraints.copy_i64,
            &[destination, VirtualRegisterId(3)],
        ));
        let mut work = EdgeWork {
            edge: e21,
            wide_case_payload: false,
            preparation: vec![escaped.blocks[2].instructions.last().unwrap().clone()],
            cleanup: Vec::new(),
        };
        rejects(escaped, &mut []);
        rejects(function.clone(), std::slice::from_mut(&mut work));
        std::mem::swap(&mut work.preparation, &mut work.cleanup);
        rejects(function.clone(), &mut [work]);
        for written in [place, p2] {
            let mut changed = function.clone();
            Arc::make_mut(&mut changed.contracts)
                .memory_accesses
                .push(SelectedMemoryAccess {
                    instruction: SelectedInstructionId(10),
                    origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
                    place: written,
                    byte_offset: 0,
                    byte_count: 8,
                    role: SelectedMemoryAccessRole::WritePlace,
                });
            rejects(changed, &mut []);
        }
    }
    let dissolved = share(
        0,
        &mut function,
        &mut [],
        &copies,
        &constraints,
        env.constraints(),
    )
    .expect("share succeeds");
    assert_eq!(dissolved.operations.len(), copies.len());
    drop_copies(&mut function, dissolved, None);
    assert!(function.instructions_and_terminators().all(|row| !matches!(
        row.kind,
        SelectedInstructionKind::CopyBytes | SelectedInstructionKind::MaterializeI64 { .. }
    )));

    // S2 must be merged into S1, leaving 1 canonical StructuralBlockParameter slot.
    assert_eq!(function.local_storage_slots.len(), 1);
    assert_eq!(function.local_storage_slots[0].id, s1);

    // Entry edge keeps its WholeValue copy into S1.
    let b0_succs =
        crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(
            &function.blocks[0].terminator,
        );
    assert!(matches!(
        b0_succs.get(0).unwrap().structural_bindings[0].transport,
        SelectedStructuralTransport::WholeValue { destination, .. } if destination == s1
    ));

    // Both cyclic internal edges (B1 -> B2 and B2 -> B1) must be cleared to Unused.
    let b1_succs =
        crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(
            &function.blocks[1].terminator,
        );
    assert!(matches!(
        b1_succs.get(0).unwrap().structural_bindings[0].transport,
        SelectedStructuralTransport::Unused
    ));
    let b2_succs =
        crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(
            &function.blocks[2].terminator,
        );
    assert!(matches!(
        b2_succs.get(0).unwrap().structural_bindings[0].transport,
        SelectedStructuralTransport::Unused
    ));
}

#[test]
fn dominators_euler_handles_diamond_loop_and_unreachable_blocks() {
    // CFG: 0 -> {1, 2}, 1 -> {3}, 2 -> {3}, 3 -> {4, 5}, 4 -> {3}, block 6 unreachable.
    let succ_offsets = [0, 2, 3, 4, 6, 7, 7, 7];
    let succ_targets = [1, 2, 3, 3, 4, 5, 3];
    let pred_offsets = [0, 0, 1, 2, 5, 6, 7, 7];
    let pred_targets = [0, 0, 1, 2, 4, 3, 3];
    let dom = compute_dominators_from_csr(
        7,
        0,
        &succ_offsets,
        &succ_targets,
        &pred_offsets,
        &pred_targets,
    );
    for target in 0..6 {
        assert!(dom.dominates(0, target));
    }
    assert!(dom.dominates(3, 4));
    assert!(dom.dominates(3, 5));
    assert!(!dom.dominates(1, 3));
    assert!(!dom.dominates(2, 3));
    assert!(!dom.dominates(4, 5));
    assert!(!dom.dominates(3, 0));
    assert!(!dom.dominates(0, 6));
    assert!(!dom.dominates(6, 6));
    assert!(!dom.dominates(6, 0));
}

#[test]
fn local_slot_address_table_rehashes_and_preserves_first_entry() {
    let mut table = LocalSlotAddressTable::default();
    for step in (1u32..=36).rev() {
        let slot = LocalStorageSlotId::InvocationResult {
            edge: semantic_vocabulary::EdgeId::new(u64::from(step * 5)).unwrap(),
        };
        table.insert_if_absent(slot, VirtualRegisterId(step));
        table.insert_if_absent(slot, VirtualRegisterId(step + 500));
    }
    assert!(table.slots.is_some());
    for step in 1u32..=36 {
        let slot = LocalStorageSlotId::InvocationResult {
            edge: semantic_vocabulary::EdgeId::new(u64::from(step * 5)).unwrap(),
        };
        assert_eq!(table.get(slot), Some(VirtualRegisterId(step)));
    }
    let missing = LocalStorageSlotId::InvocationResult {
        edge: semantic_vocabulary::EdgeId::new(9999).unwrap(),
    };
    assert_eq!(table.get(missing), None);
}

#[test]
fn local_slot_byte_size_lookup_preserves_first_match_for_inline_and_sorted_paths() {
    let make_slot = |raw: u64, byte_size: u32| selected_instructions::SelectedLocalStorageSlot {
        id: LocalStorageSlotId::InvocationResult {
            edge: semantic_vocabulary::EdgeId::new(raw).unwrap(),
        },
        byte_size,
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(
            LocalStorageSlotId::InvocationResult {
                edge: semantic_vocabulary::EdgeId::new(raw).unwrap(),
            },
        ),
    };
    let small = vec![make_slot(5, 16), make_slot(2, 8), make_slot(5, 64)];
    let small_lookup = LocalSlotByteSizeLookup::new(&small);
    assert!(small_lookup.sorted.is_empty());
    assert_eq!(small_lookup.byte_size(small[0].id), Some(16));
    assert_eq!(small_lookup.byte_size(small[1].id), Some(8));

    let mut large: Vec<_> = (1u64..=24)
        .rev()
        .map(|k| make_slot(k, (k as u32) * 8))
        .collect();
    large.push(make_slot(7, 999));
    let large_lookup = LocalSlotByteSizeLookup::new(&large);
    assert!(!large_lookup.sorted.is_empty());
    assert_eq!(
        large_lookup.byte_size(LocalStorageSlotId::InvocationResult {
            edge: semantic_vocabulary::EdgeId::new(7).unwrap(),
        }),
        Some(56)
    );
    assert_eq!(
        large_lookup.byte_size(LocalStorageSlotId::InvocationResult {
            edge: semantic_vocabulary::EdgeId::new(99).unwrap(),
        }),
        None
    );
}

#[test]
fn solve_roots_does_not_freeze_non_invariant_join_on_transient_invariant() {
    let make_slot =
        |raw: u64, has_opaque_edge: bool, incoming_start: u32, incoming_end: u32| SlotInfo {
            slot_id: LocalStorageSlotId::InvocationResult {
                edge: semantic_vocabulary::EdgeId::new(raw).unwrap(),
            },
            block_idx: raw as u32,
            byte_size: 16,
            alignment: 8,
            structural_type: StructuralTypeId::new(1).unwrap(),
            access: StructuralAccess::Owned,
            kind: SlotKind::WholeValue,
            unwritten: true,
            has_case_dispatch: false,
            address_promotable: false,
            has_opaque_edge,
            incoming_start,
            incoming_end,
        };
    // Slot 0: Pass-1 invariant Register(77).
    // Slot 1: Anchor (opaque edge).
    // Slot 2: Propagates Anchor(1) from Slot 1 (starts Top in Pass 2).
    // Slot 3: Join of Slot 0 (Invariant(77)) and Slot 2 (Top -> Anchor(1)).
    // When Slot 3 pops before Slot 2, it transiently evaluates to Invariant(77)
    // and MUST still be re-enqueued and lowered to Bottom once Slot 2 settles.
    let analysis = SlotAnalysis {
        entry_idx: 0,
        entry_has_preds: false,
        slots: vec![
            make_slot(1, false, 0, 1),
            make_slot(2, true, 1, 2),
            make_slot(3, false, 2, 3),
            make_slot(4, false, 3, 5),
        ],
        incoming_edges: vec![
            EdgeSource::Invariant(InvariantSource::Register(VirtualRegisterId(77))),
            EdgeSource::Opaque,
            EdgeSource::BlockSlot(1),
            EdgeSource::BlockSlot(0),
            EdgeSource::BlockSlot(2),
        ],
    };
    let solved = solve_roots(&analysis);
    assert_eq!(
        solved[0],
        Lattice::Single(Root::Invariant(InvariantSource::Register(
            VirtualRegisterId(77)
        )))
    );
    assert_eq!(solved[1], Lattice::Single(Root::AnchorSlot(1)));
    assert_eq!(solved[2], Lattice::Single(Root::AnchorSlot(1)));
    assert_eq!(solved[3], Lattice::Bottom);
}
