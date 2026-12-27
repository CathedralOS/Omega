// Unit tests for view-descriptor hoisting/reuse, local-slot forwarding,
// call-free pure SSA CSE, cross-call float constant reuse, and loop hoisting.

fn cleanup(function: &mut SelectedFunction) {
    super::cleanup(function, None, None);
}
use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
    SelectedFunction, SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedOperand, SelectedTerminator, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, PlaceId, ScalarType,
    StructuralPlaceKind, StructuralTypeId, ValueId,
};
use std::sync::Arc;
use target_vocabulary::LegalizedStructuralContract;
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity, StructuralPlaceDeclaration,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
};

fn u64_ty() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
}

fn op(operand: u16, reg: u32, access: RegisterOperandAccess) -> SelectedOperand {
    SelectedOperand {
        operand,
        virtual_register: VirtualRegisterId(reg),
        class: RegisterClassId(0),
        access,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    }
}

fn vreg(id: u32, origin: VirtualRegisterOrigin) -> VirtualRegister {
    VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_ty(),
        class: RegisterClassId(0),
        origin,
        definition_site: None,
        entry_fixed_view: None,
    }
}

fn inst(
    id: u32,
    kind: SelectedInstructionKind,
    operands: Vec<SelectedOperand>,
) -> SelectedInstruction {
    SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: RegisterConstraintKey::instruction(0),
        operands: operands.into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: Default::default(),
    }
}

pub(super) fn make_view_function(
    mut instructions: Vec<SelectedInstruction>,
    virtual_registers: Vec<VirtualRegister>,
    memory_accesses: Vec<SelectedMemoryAccess>,
    live_out_reg: u32,
) -> SelectedFunction {
    let place = PlaceId::new(1).unwrap();
    let view_ty = StructuralTypeId::new(1).unwrap();
    let keep_id = instructions.len() as u32;
    instructions.push(inst(
        keep_id,
        SelectedInstructionKind::CompareI64Zero,
        vec![op(0, live_out_reg, RegisterOperandAccess::Use)],
    ));
    let ret_id = SelectedInstructionId(instructions.len() as u32);
    let ret = SelectedInstruction {
        id: ret_id,
        kind: SelectedInstructionKind::ReturnUnit,
        constraint: RegisterConstraintKey::instruction(0),
        operands: Default::default(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: Default::default(),
    };
    let block = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions,
        terminator: SelectedTerminator::Return {
            instruction: ret,
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    };
    SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: vec![StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    requires: Vec::new(),
                    quotient_carrier: None,
                    id: view_ty,
                    identity: TerminalIdentityIndex(1),
                    owns_linear_claim: false,
                    no_code_affine_cleanup: false,
                    multiplicity: StructuralMultiplicity::Affine,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    scalar_restriction: None,
                    shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                        access: Some(StructuralAccess::SharedBorrow),
                    }),
                }]
                .into(),
                parameters: Vec::new(),
                structural_places: vec![StructuralPlaceDeclaration {
                    id: place,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(1).unwrap(),
                        structural_type: view_ty,
                    },
                }],
                entry_claims: Vec::new(),
                block_entry_claims: Vec::new(),
                published_service_ceiling: Vec::new(),
            }),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses,
            boundary_settlements: Vec::new(),
            virtual_registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![block].into(),
    }
}

#[test]
fn eliminates_dead_view_len_load_and_reuses_ptr_across_element_write() {
    let place = PlaceId::new(1).unwrap();
    let slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(1).unwrap(),
        place,
    };
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            2,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            3,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            4,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 3, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            5,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            6,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 3, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Use),
                op(2, 5, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let vregs = [(0, 0), (1, 1), (2, 2), (3, 3), (4, 5), (5, 6)]
        .into_iter()
        .map(|(id, def_inst)| {
            vreg(
                id,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(def_inst),
                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                },
            )
        })
        .collect();
    let accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(0),
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap()),
            place,
            role: SelectedMemoryAccessRole::AddressLocal { slot },
            byte_offset: 0,
            byte_count: 16,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(2),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 8,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(3),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 0,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(4),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
            place: PlaceId::new(2).unwrap(),
            role: SelectedMemoryAccessRole::WritePlace,
            byte_offset: 0,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(5),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(4).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 0,
            byte_count: 8,
        },
    ];
    let mut function = make_view_function(instructions, vregs, accesses, 5);
    cleanup(&mut function);

    let kinds: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert_eq!(
        kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::FrameAddress { .. }))
            .count(),
        1,
        "FrameAddress (AddressLocal) must be preserved"
    );
    assert_eq!(
        kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::Load64 { byte_offset: 8 }))
            .count(),
        0,
        "dead .len Load64(+8) must be deleted"
    );
    assert_eq!(
        kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::CopyI64))
            .count(),
        0,
        "CopyI64 freed by dead .len Load64(+8) must be deleted"
    );
    assert_eq!(
        kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::Load64 { byte_offset: 0 }))
            .count(),
        1,
        "second .ptr Load64(+0) across disjoint place write must reuse first load"
    );
}

#[test]
fn descriptor_write_and_call_invalidate_cached_view_ptr() {
    let place = PlaceId::new(1).unwrap();
    let slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(1).unwrap(),
        place,
    };
    let build_with_barrier =
        |barrier: SelectedInstruction, barrier_access: Option<SelectedMemoryAccess>| {
            let instructions = vec![
                inst(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    vec![op(0, 0, RegisterOperandAccess::Def)],
                ),
                inst(
                    1,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    vec![
                        op(0, 0, RegisterOperandAccess::Use),
                        op(1, 1, RegisterOperandAccess::Def),
                    ],
                ),
                barrier,
                inst(
                    3,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    vec![
                        op(0, 0, RegisterOperandAccess::Use),
                        op(1, 2, RegisterOperandAccess::Def),
                    ],
                ),
                inst(
                    4,
                    SelectedInstructionKind::WrappingAddI64,
                    vec![
                        op(0, 1, RegisterOperandAccess::Use),
                        op(1, 2, RegisterOperandAccess::Use),
                        op(2, 3, RegisterOperandAccess::Def),
                    ],
                ),
            ];
            let vregs = vec![
                vreg(
                    0,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(1).unwrap(),
                    },
                ),
                vreg(
                    1,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: ValueId::new(2).unwrap(),
                    },
                ),
                vreg(
                    2,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(3),
                        source_value: ValueId::new(3).unwrap(),
                    },
                ),
                vreg(
                    3,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(4),
                        source_value: ValueId::new(4).unwrap(),
                    },
                ),
            ];
            let mut accesses = vec![
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(0),
                    origin: SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap()),
                    place,
                    role: SelectedMemoryAccessRole::AddressLocal { slot },
                    byte_offset: 0,
                    byte_count: 16,
                },
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(1),
                    origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                    place,
                    role: SelectedMemoryAccessRole::ReadPlace,
                    byte_offset: 0,
                    byte_count: 8,
                },
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(3),
                    origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
                    place,
                    role: SelectedMemoryAccessRole::ReadPlace,
                    byte_offset: 0,
                    byte_count: 8,
                },
            ];
            if let Some(a) = barrier_access {
                accesses.push(a);
            }
            make_view_function(instructions, vregs, accesses, 3)
        };

    // Negative 1: a partial WriteLocal to the descriptor's own slot must
    // invalidate the view-descriptor cache without triggering 64-bit store forwarding.
    let mut func_write = build_with_barrier(
        inst(
            2,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        Some(SelectedMemoryAccess {
            instruction: SelectedInstructionId(2),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
            place,
            role: SelectedMemoryAccessRole::WriteLocal { slot },
            byte_offset: 0,
            byte_count: 4,
        }),
    );
    cleanup(&mut func_write);
    let ptr_loads_write = func_write.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    assert_eq!(
        ptr_loads_write, 2,
        "WriteLocal to the view descriptor slot must invalidate cached .ptr load"
    );

    // Negative 2: Call instruction must invalidate the cache.
    let mut func_call = build_with_barrier(
        inst(
            2,
            SelectedInstructionKind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(2).unwrap(),
                ),
            },
            Vec::new(),
        ),
        None,
    );
    cleanup(&mut func_call);
    let ptr_loads_call = func_call.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    assert_eq!(
        ptr_loads_call, 2,
        "Call instruction must invalidate cached .ptr load"
    );
}

#[test]
fn tied_use_prevents_view_descriptor_ptr_substitution() {
    let place = PlaceId::new(1).unwrap();
    let slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(1).unwrap(),
        place,
    };
    let mut tied_def = op(2, 3, RegisterOperandAccess::Def);
    tied_def.tied_to = Some(1);
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            2,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            3,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
                tied_def,
            ],
        ),
    ];
    let vregs = (0..4)
        .map(|id| {
            vreg(
                id,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(id),
                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                },
            )
        })
        .collect();
    let accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(0),
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap()),
            place,
            role: SelectedMemoryAccessRole::AddressLocal { slot },
            byte_offset: 0,
            byte_count: 16,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(1),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 0,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(2),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 0,
            byte_count: 8,
        },
    ];
    let mut function = make_view_function(instructions, vregs, accesses, 3);
    cleanup(&mut function);
    let ptr_loads = function.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    assert_eq!(
        ptr_loads, 2,
        "second .ptr load consumed by a tied operand must not be substituted"
    );
}

#[test]
fn reuses_view_ptr_in_successor_block_through_entry_copy() {
    let place = PlaceId::new(1).unwrap();
    let entry_instructions = vec![inst(
        0,
        SelectedInstructionKind::CopyI64,
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 1, RegisterOperandAccess::Def),
        ],
    )];
    let loop_instructions = vec![
        inst(
            2,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            3,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            4,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            5,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 4, RegisterOperandAccess::Use),
                op(1, 5, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            6,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 3, RegisterOperandAccess::Use),
                op(1, 5, RegisterOperandAccess::Use),
                op(2, 6, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let mut vregs = vec![vreg(
        0,
        VirtualRegisterOrigin::StructuralParameter {
            place,
            parameter_index: 0,
        },
    )];
    for id in 1..7u32 {
        vregs.push(vreg(
            id,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(id),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
        ));
    }
    let accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(3),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 0,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(5),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 0,
            byte_count: 8,
        },
    ];
    let mut function = make_view_function(entry_instructions, vregs, accesses, 6);
    let entry_block = function.blocks[0].id;
    let loop_block = selected_instructions::SelectedBlockId(1);
    let ret_term = function.blocks[0].terminator.clone();
    function.blocks[0].terminator = selected_instructions::SelectedTerminator::Jump {
        instruction: inst(1, SelectedInstructionKind::Jump, Vec::new()),
        successor: selected_instructions::SelectedSuccessor {
            role: selected_instructions::SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: loop_block,
            source_target: BlockId::new(2).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    function.blocks.push(SelectedBlock {
        id: loop_block,
        origin: selected_instructions::SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: loop_instructions,
        terminator: ret_term,
    });
    assert_eq!(function.entry_block, entry_block);
    cleanup(&mut function);

    let ptr_loads = function.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    assert_eq!(
        ptr_loads, 1,
        "second .ptr load in successor block must reuse the first through entry CopyI64"
    );
    let loop_copies = function.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::CopyI64))
        .count();
    assert_eq!(
        loop_copies, 1,
        "dead CopyI64 feeding the eliminated .ptr load must also be removed"
    );
}

#[test]
fn hoists_loop_descriptor_loads_across_a_backing_span_write() {
    let place = PlaceId::new(1).unwrap();
    let entry_instructions = vec![inst(
        0,
        SelectedInstructionKind::CopyI64,
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 1, RegisterOperandAccess::Def),
        ],
    )];
    let loop_instructions = vec![
        inst(
            2,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            3,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            4,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Use),
                op(2, 4, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            6,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 1,
            },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Use),
            ],
        ),
    ];
    let mut vregs = vec![vreg(
        0,
        VirtualRegisterOrigin::StructuralParameter {
            place,
            parameter_index: 0,
        },
    )];
    for id in 1..5u32 {
        vregs.push(vreg(
            id,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(id),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
        ));
    }
    let accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(6),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
            place,
            role: SelectedMemoryAccessRole::WriteByteSpan {
                length: ValueId::new(3).unwrap(),
                obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [1; 32],
                ),
            },
            byte_offset: 0,
            byte_count: 1,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(2),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 0,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(3),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 8,
            byte_count: 8,
        },
    ];
    let mut function = make_view_function(entry_instructions, vregs, accesses, 4);
    let loop_block = SelectedBlockId(1);
    let exit_block = SelectedBlockId(2);
    let ret_term = function.blocks[0].terminator.clone();
    function.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: inst(1, SelectedInstructionKind::Jump, Vec::new()),
        successor: selected_instructions::SelectedSuccessor {
            role: selected_instructions::SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: loop_block,
            source_target: BlockId::new(2).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    function.blocks.push(SelectedBlock {
        id: loop_block,
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: loop_instructions,
        terminator: SelectedTerminator::ConditionalBranchZero {
            instruction: inst(
                5,
                SelectedInstructionKind::ConditionalBranchZero,
                vec![op(0, 4, RegisterOperandAccess::Use)],
            ),
            when_nonzero: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: loop_block,
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_zero: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: exit_block,
                source_target: BlockId::new(3).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    });
    function.blocks.push(SelectedBlock {
        id: exit_block,
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: Vec::new(),
        terminator: ret_term,
    });

    cleanup(&mut function);

    let entry_loads = function.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    let loop_loads = function.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(entry_loads, 2, "entry block must hoist both .ptr and .len");
    assert_eq!(loop_loads, 0, "loop block must have zero descriptor loads");
}

#[test]
fn does_not_hoist_when_descriptor_place_is_written() {
    let place = PlaceId::new(1).unwrap();
    let entry_instructions = vec![inst(
        0,
        SelectedInstructionKind::CopyI64,
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 1, RegisterOperandAccess::Def),
        ],
    )];
    let loop_instructions = vec![
        inst(
            2,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            3,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
            ],
        ),
    ];
    let mut vregs = vec![vreg(
        0,
        VirtualRegisterOrigin::StructuralParameter {
            place,
            parameter_index: 0,
        },
    )];
    for id in 1..3u32 {
        vregs.push(vreg(
            id,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(id),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
        ));
    }
    let accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(2),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 0,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(3),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
            place,
            role: SelectedMemoryAccessRole::WritePlace,
            byte_offset: 0,
            byte_count: 8,
        },
    ];
    let mut function = make_view_function(entry_instructions, vregs, accesses, 2);
    let loop_block = SelectedBlockId(1);
    let exit_block = SelectedBlockId(2);
    let ret_term = function.blocks[0].terminator.clone();
    function.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: inst(1, SelectedInstructionKind::Jump, Vec::new()),
        successor: selected_instructions::SelectedSuccessor {
            role: selected_instructions::SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: loop_block,
            source_target: BlockId::new(2).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    function.blocks.push(SelectedBlock {
        id: loop_block,
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: loop_instructions,
        terminator: SelectedTerminator::ConditionalBranchZero {
            instruction: inst(
                4,
                SelectedInstructionKind::ConditionalBranchZero,
                vec![op(0, 2, RegisterOperandAccess::Use)],
            ),
            when_nonzero: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: loop_block,
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_zero: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: exit_block,
                source_target: BlockId::new(3).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    });
    function.blocks.push(SelectedBlock {
        id: exit_block,
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: Vec::new(),
        terminator: ret_term,
    });

    cleanup(&mut function);

    let entry_loads = function.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    let loop_loads = function.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(entry_loads, 0, "written descriptor must not be hoisted");
    assert_eq!(loop_loads, 1, "loop load must stay inside the loop");
}

#[test]
fn write_local_and_explicit_copy_bytes_do_not_block_entry_descriptor_hoisting() {
    let place = PlaceId::new(1).unwrap();
    let local_slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(1).unwrap(),
        place: PlaceId::new(9).unwrap(),
    };
    let entry_instructions = vec![inst(
        0,
        SelectedInstructionKind::CopyI64,
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 1, RegisterOperandAccess::Def),
        ],
    )];
    let loop_instructions = vec![
        inst(
            2,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
        // CopyBytes with an explicit WriteLocal destination writes only to
        // a function-local slot, never to the caller-owned entry descriptor.
        inst(
            3,
            SelectedInstructionKind::CopyBytes,
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
    ];
    let mut vregs = vec![vreg(
        0,
        VirtualRegisterOrigin::StructuralParameter {
            place,
            parameter_index: 0,
        },
    )];
    for id in 1..3u32 {
        vregs.push(vreg(
            id,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(id),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
        ));
    }
    let accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(2),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 0,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(3),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
            place,
            role: SelectedMemoryAccessRole::WriteLocal { slot: local_slot },
            byte_offset: 0,
            byte_count: 8,
        },
    ];
    let mut function = make_view_function(entry_instructions, vregs, accesses, 2);
    let loop_block = SelectedBlockId(1);
    let exit_block = SelectedBlockId(2);
    let ret_term = function.blocks[0].terminator.clone();
    function.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: inst(1, SelectedInstructionKind::Jump, Vec::new()),
        successor: selected_instructions::SelectedSuccessor {
            role: selected_instructions::SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: loop_block,
            source_target: BlockId::new(2).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    function.blocks.push(SelectedBlock {
        id: loop_block,
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: loop_instructions,
        terminator: SelectedTerminator::ConditionalBranchZero {
            instruction: inst(
                4,
                SelectedInstructionKind::ConditionalBranchZero,
                vec![op(0, 2, RegisterOperandAccess::Use)],
            ),
            when_nonzero: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: loop_block,
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_zero: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: exit_block,
                source_target: BlockId::new(3).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    });
    function.blocks.push(SelectedBlock {
        id: exit_block,
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: Vec::new(),
        terminator: ret_term,
    });

    cleanup(&mut function);

    let entry_loads = function.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    let loop_loads = function.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(entry_loads, 1, "entry descriptor should be hoisted");
    assert_eq!(loop_loads, 0, "loop load should reuse hoisted entry word");
}

#[test]
fn packed_simd_explicit_writes_and_reg_ops_preserve_entry_descriptor_hoisting() {
    let build_case = |packed_write_place: Option<PlaceId>| {
        let descriptor_place = PlaceId::new(1).unwrap();
        let entry_instructions = vec![inst(
            0,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Def),
            ],
        )];
        let loop_instructions = vec![
            inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                3,
                SelectedInstructionKind::PackedCmpEqU8x16,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                    op(2, 1, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::PackedBitOrU8x16Reg,
                vec![
                    op(0, 3, RegisterOperandAccess::Def),
                    op(1, 2, RegisterOperandAccess::Use),
                    op(2, 2, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::PackedMovemaskU8x16,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
        ];
        let mut vregs = vec![vreg(
            0,
            VirtualRegisterOrigin::StructuralParameter {
                place: descriptor_place,
                parameter_index: 0,
            },
        )];
        for id in 1..4u32 {
            vregs.push(vreg(
                id,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(id),
                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                },
            ));
        }
        let mut accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(2),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                place: descriptor_place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(5),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
                place: PlaceId::new(8).unwrap(),
                role: SelectedMemoryAccessRole::WritePlace,
                byte_offset: 0,
                byte_count: 2,
            },
        ];
        if let Some(write_place) = packed_write_place {
            accesses.push(SelectedMemoryAccess {
                instruction: SelectedInstructionId(3),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
                place: write_place,
                role: SelectedMemoryAccessRole::WritePlace,
                byte_offset: 0,
                byte_count: 16,
            });
        }
        let mut function = make_view_function(entry_instructions, vregs, accesses, 2);
        let loop_block = SelectedBlockId(1);
        let exit_block = SelectedBlockId(2);
        let ret_term = function.blocks[0].terminator.clone();
        function.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: inst(1, SelectedInstructionKind::Jump, Vec::new()),
            successor: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: loop_block,
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };
        function.blocks.push(SelectedBlock {
            id: loop_block,
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: loop_instructions,
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: inst(
                    6,
                    SelectedInstructionKind::ConditionalBranchZero,
                    vec![op(0, 2, RegisterOperandAccess::Use)],
                ),
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: loop_block,
                    source_target: BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: exit_block,
                    source_target: BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        });
        function.blocks.push(SelectedBlock {
            id: exit_block,
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term,
        });
        cleanup(&mut function);
        let entry_loads = function.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count();
        let loop_loads = function.blocks[1]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count();
        (entry_loads, loop_loads)
    };

    // Positive: packed SIMD instructions writing distinct explicit places and
    // register-only packed SIMD ops leave the entry view descriptor immutable.
    assert_eq!(
        build_case(Some(PlaceId::new(7).unwrap())),
        (1, 0),
        "distinct packed SIMD WritePlace must allow entry descriptor hoisting"
    );

    // Negative twin 1: missing explicit write access on PackedCmpEqU8x16 must
    // remain opaque and block hoisting.
    assert_eq!(
        build_case(None),
        (0, 1),
        "packed SIMD instruction without explicit write access must block hoisting"
    );

    // Negative twin 2: PackedCmpEqU8x16 writing the descriptor's own place must
    // block hoisting.
    assert_eq!(
        build_case(Some(PlaceId::new(1).unwrap())),
        (0, 1),
        "packed SIMD write targeting the descriptor place must block hoisting"
    );
}

#[test]
fn forward_local_slot_loads_forwards_store64_and_respects_calls_and_work() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};

    let slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(1).unwrap(),
        place: PlaceId::new(10).unwrap(),
    };
    let work_op = OperationId::new(77).unwrap();
    let make_load = |id: u32, addr_reg: u32, dst_reg: u32, with_work: bool| {
        let mut i = inst(
            id,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, addr_reg, RegisterOperandAccess::Use),
                op(1, dst_reg, RegisterOperandAccess::Def),
            ],
        );
        if with_work {
            i.provenance = selected_instructions::SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![work_op],
                    values: Vec::new(),
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Operation(work_op),
                        units: 1,
                    }],
                },
            );
        }
        i
    };

    // Positive 1 (call-free): Store64 -> FrameAddress -> Load64 (with WorkSettlement)
    // forwards `v0` and preserves work on the block terminator.
    let call_free_instructions = vec![
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(42),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Use)],
        ),
        inst(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        make_load(3, 1, 2, true),
    ];
    let call_free_vregs = vec![
        vreg(
            0,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(1).unwrap(),
            },
        ),
        vreg(
            1,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ValueId::new(2).unwrap(),
            },
        ),
        vreg(
            2,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(3),
                source_value: ValueId::new(3).unwrap(),
            },
        ),
    ];
    let mut call_free_fn =
        make_view_function(call_free_instructions, call_free_vregs, Vec::new(), 2);
    cleanup(&mut call_free_fn);
    assert_eq!(
        call_free_fn.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count(),
        0,
        "call-free Load64 with WorkSettlement should forward from Store64"
    );
    let term = selected_instructions::terminator_instruction(&call_free_fn.blocks[0].terminator);
    assert_eq!(
        term.provenance.work.len(),
        1,
        "forwarded load's WorkSettlement must be preserved on the terminator"
    );

    // Positive 2 + Negative: pure Load64 before CallUnit forwards while post-call Load64 stays;
    // a work-bearing Load64 before CallUnit must NOT sink work across CallUnit.
    let build_with_call = |first_load_has_work: bool| {
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(42),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Use)],
            ),
            inst(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            make_load(3, 1, 2, first_load_has_work),
            inst(
                4,
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(2).unwrap(),
                    ),
                },
                Vec::new(),
            ),
            make_load(5, 1, 3, false),
            inst(
                6,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                    op(2, 4, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(
                0,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            vreg(
                1,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            vreg(
                3,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(5),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
            vreg(
                4,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(6),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
        ];
        make_view_function(instructions, vregs, Vec::new(), 4)
    };

    let mut pure_pre_call = build_with_call(false);
    cleanup(&mut pure_pre_call);
    assert_eq!(
        pure_pre_call.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count(),
        1,
        "pure first Load64 should forward from Store64 while post-call Load64 stays"
    );

    let mut work_pre_call = build_with_call(true);
    cleanup(&mut work_pre_call);
    assert_eq!(
        work_pre_call.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count(),
        2,
        "work-bearing Load64 before CallUnit must not sink work across the call"
    );
}

#[test]
fn reuse_pure_expressions_reuses_call_free_dom_exprs_and_blocks_cross_call_merge() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};

    let make_succ = |target: u32, src_block: u64| selected_instructions::SelectedSuccessor {
        role: selected_instructions::SelectedSuccessorRole::Semantic,
        psi_edge: None,
        block: SelectedBlockId(target),
        source_target: BlockId::new(src_block).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    // Block 0 (entry): v1 = v0 + 4; branch -> block 1 (call-free) or block 2 (has call).
    // Block 1: recomputes v2 = v0 + 4 (should reuse v1, preserving work on terminator) -> block 3.
    // Block 2: CallUnit -> block 3.
    // Block 3 (merge dominated by block 0, but reachable via call in block 2):
    //   recomputes v3 = v0 + 4 -> MUST NOT reuse v1 across the call in block 2.
    let mut b1_add = inst(
        3,
        SelectedInstructionKind::AddressOffset { byte_offset: 4 },
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 2, RegisterOperandAccess::Def),
        ],
    );
    b1_add.provenance = selected_instructions::SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![OperationId::new(3).unwrap()],
            values: Vec::new(),
            edges: Vec::new(),
            obligations: vec![semantic_vocabulary::ObligationId::new(1).unwrap()],
            work: vec![WorkSettlement {
                site: PsiProvenance::Operation(OperationId::new(3).unwrap()),
                units: 1,
            }],
        },
    );

    let entry_insts = vec![
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(10),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::AddressOffset { byte_offset: 4 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let vregs = vec![
        vreg(
            0,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(1).unwrap(),
            },
        ),
        vreg(
            1,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(2).unwrap(),
            },
        ),
        vreg(
            2,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(3),
                source_value: ValueId::new(3).unwrap(),
            },
        ),
        vreg(
            3,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(7),
                source_value: ValueId::new(4).unwrap(),
            },
        ),
        vreg(
            4,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(4),
                source_value: ValueId::new(5).unwrap(),
            },
        ),
    ];
    let mut function = make_view_function(entry_insts, vregs, Vec::new(), 3);
    let ret_term = function.blocks[0].terminator.clone();
    function.blocks[0].terminator = SelectedTerminator::ConditionalBranchZero {
        instruction: inst(
            2,
            SelectedInstructionKind::ConditionalBranchZero,
            vec![op(0, 1, RegisterOperandAccess::Use)],
        ),
        when_nonzero: make_succ(1, 2),
        when_zero: make_succ(2, 3),
    };
    function.blocks.push(SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: vec![
            b1_add,
            inst(
                4,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                    op(2, 4, RegisterOperandAccess::Def),
                ],
            ),
        ],
        terminator: SelectedTerminator::Jump {
            instruction: inst(5, SelectedInstructionKind::Jump, Vec::new()),
            successor: make_succ(3, 4),
        },
    });
    function.blocks.push(SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: vec![inst(
            6,
            SelectedInstructionKind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(2).unwrap(),
                ),
            },
            Vec::new(),
        )],
        terminator: SelectedTerminator::Jump {
            instruction: inst(8, SelectedInstructionKind::Jump, Vec::new()),
            successor: make_succ(3, 4),
        },
    });
    function.blocks.push(SelectedBlock {
        id: SelectedBlockId(3),
        origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
        instructions: vec![inst(
            7,
            SelectedInstructionKind::AddressOffset { byte_offset: 4 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        )],
        terminator: ret_term,
    });

    cleanup(&mut function);

    let b1_adds = function.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::AddressOffset { .. }))
        .count();
    let b3_adds = function.blocks[3]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::AddressOffset { .. }))
        .count();
    assert_eq!(
        b1_adds, 0,
        "call-free dominated block 1 must reuse entry's `v0 + 4`"
    );
    assert_eq!(
        selected_instructions::terminator_instruction(&function.blocks[1].terminator)
            .provenance
            .work
            .len(),
        1,
        "block 1 terminator must preserve removed add's WorkSettlement"
    );
    assert_eq!(
        b3_adds, 1,
        "merge block 3 reachable via call in block 2 must not reuse entry's `v0 + 4` across the call"
    );
}

#[test]
fn reuse_pure_expressions_preserves_distinct_fixed_view_uses() {
    let f64_vreg = |id: u32, inst_id: u32, val_id: u64| -> VirtualRegister {
        let mut reg = vreg(
            id,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(inst_id),
                source_value: ValueId::new(val_id).unwrap(),
            },
        );
        reg.scalar_type = ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64);
        reg.class = RegisterClassId(1);
        reg
    };

    let mut arg0 = op(0, 1, RegisterOperandAccess::Use);
    arg0.class = RegisterClassId(1);
    arg0.fixed_view = Some(register_model::RegisterViewId(71));
    let mut arg1 = op(1, 2, RegisterOperandAccess::Use);
    arg1.class = RegisterClassId(1);
    arg1.fixed_view = Some(register_model::RegisterViewId(72));

    let fp_def = |operand: u16, reg: u32| {
        let mut operand_desc = op(operand, reg, RegisterOperandAccess::Def);
        operand_desc.class = RegisterClassId(1);
        operand_desc
    };
    let fp_use = |operand: u16, reg: u32| {
        let mut operand_desc = op(operand, reg, RegisterOperandAccess::Use);
        operand_desc.class = RegisterClassId(1);
        operand_desc
    };

    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(0x3ff0_0000_0000_0000),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        // Two identical `BitsToFloat64` defs feeding distinct fixed call argument views.
        inst(
            1,
            SelectedInstructionKind::BitsToFloat64,
            vec![op(0, 0, RegisterOperandAccess::Use), fp_def(1, 1)],
        ),
        inst(
            2,
            SelectedInstructionKind::BitsToFloat64,
            vec![op(0, 0, RegisterOperandAccess::Use), fp_def(1, 2)],
        ),
        inst(
            3,
            SelectedInstructionKind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(2).unwrap(),
                ),
            },
            vec![arg0, arg1],
        ),
        // Two identical unpinned `BitsToFloat64` defs after the call must still merge.
        inst(
            4,
            SelectedInstructionKind::BitsToFloat64,
            vec![op(0, 0, RegisterOperandAccess::Use), fp_def(1, 3)],
        ),
        inst(
            5,
            SelectedInstructionKind::BitsToFloat64,
            vec![op(0, 0, RegisterOperandAccess::Use), fp_def(1, 4)],
        ),
        inst(
            6,
            SelectedInstructionKind::Float64ToBits,
            vec![fp_use(0, 3), op(1, 5, RegisterOperandAccess::Def)],
        ),
        inst(
            7,
            SelectedInstructionKind::Float64ToBits,
            vec![fp_use(0, 4), op(1, 6, RegisterOperandAccess::Def)],
        ),
        inst(
            8,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 5, RegisterOperandAccess::Use),
                op(1, 6, RegisterOperandAccess::Use),
                op(2, 7, RegisterOperandAccess::Def),
            ],
        ),
    ];

    let vregs = vec![
        vreg(
            0,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(1).unwrap(),
            },
        ),
        f64_vreg(1, 1, 2),
        f64_vreg(2, 2, 3),
        f64_vreg(3, 4, 4),
        f64_vreg(4, 5, 5),
        vreg(
            5,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(6),
                source_value: ValueId::new(6).unwrap(),
            },
        ),
        vreg(
            6,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(7),
                source_value: ValueId::new(7).unwrap(),
            },
        ),
        vreg(
            7,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(8),
                source_value: ValueId::new(8).unwrap(),
            },
        ),
    ];

    let mut function = make_view_function(instructions, vregs, Vec::new(), 7);
    cleanup(&mut function);

    let call = function.blocks[0]
        .instructions
        .iter()
        .find(|i| matches!(i.kind, SelectedInstructionKind::CallUnit { .. }))
        .expect("call must remain");
    assert_ne!(
        call.operands[0].virtual_register, call.operands[1].virtual_register,
        "CSE must not merge registers pinned to distinct fixed views on the same call"
    );
    let bitcasts = function.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::BitsToFloat64))
        .count();
    assert_eq!(
        bitcasts, 3,
        "the two fixed-view bitcasts must stay distinct while the two unpinned post-call bitcasts merge into one"
    );
}

#[test]
fn hoists_and_reuses_aliased_view_descriptor_and_respects_alias_write() {
    let entry_place = PlaceId::new(1).unwrap();
    let alias_place = PlaceId::new(2).unwrap();

    let build = |with_alias_write: bool| {
        let entry_instructions = vec![inst(
            0,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Def),
            ],
        )];
        let mut loop_instructions = vec![
            inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                3,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                    op(2, 4, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(
                0,
                VirtualRegisterOrigin::StructuralParameter {
                    place: entry_place,
                    parameter_index: 0,
                },
            ),
            vreg(
                1,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            vreg(
                3,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
            vreg(
                4,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
        ];
        let mut accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(2),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                place: alias_place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(3),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
                place: alias_place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
        ];
        if with_alias_write {
            loop_instructions.insert(
                1,
                inst(
                    6,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    vec![
                        op(0, 1, RegisterOperandAccess::Use),
                        op(1, 2, RegisterOperandAccess::Use),
                    ],
                ),
            );
            accesses.push(SelectedMemoryAccess {
                instruction: SelectedInstructionId(6),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
                place: alias_place,
                role: SelectedMemoryAccessRole::WritePlace,
                byte_offset: 0,
                byte_count: 8,
            });
        }
        let mut function = make_view_function(entry_instructions, vregs, accesses, 4);
        let contracts = Arc::make_mut(&mut function.contracts);
        contracts
            .structural
            .as_mut()
            .expect("structural contract")
            .structural_places
            .push(StructuralPlaceDeclaration {
                id: alias_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(10).unwrap(),
                    structural_type: StructuralTypeId::new(1).unwrap(),
                },
            });
        let loop_block = SelectedBlockId(1);
        let exit_block = SelectedBlockId(2);
        let ret_term = function.blocks[0].terminator.clone();
        function.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: inst(1, SelectedInstructionKind::Jump, Vec::new()),
            successor: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: loop_block,
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };
        function.blocks.push(SelectedBlock {
            id: loop_block,
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: loop_instructions,
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: inst(
                    5,
                    SelectedInstructionKind::ConditionalBranchZero,
                    vec![op(0, 4, RegisterOperandAccess::Use)],
                ),
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: loop_block,
                    source_target: BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: exit_block,
                    source_target: BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        });
        function.blocks.push(SelectedBlock {
            id: exit_block,
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term,
        });
        function
    };

    // Positive: reads tagged with dissolved alias_place hoist to entry and disappear from the loop.
    let mut positive = build(false);
    cleanup(&mut positive);
    let entry_loads = positive.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    let loop_loads = positive.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    assert_eq!(
        entry_loads, 1,
        "aliased loop descriptor load must hoist to entry"
    );
    assert_eq!(
        loop_loads, 0,
        "loop descriptor loads must reuse the hoisted entry load"
    );

    // Negative: WritePlace on alias_place blocks hoisting and invalidates within-block reuse.
    let mut negative = build(true);
    cleanup(&mut negative);
    let neg_entry_loads = negative.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    let neg_loop_loads = negative.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    assert_eq!(
        neg_entry_loads, 0,
        "WritePlace on alias_place must prevent entry hoisting"
    );
    assert_eq!(
        neg_loop_loads, 2,
        "WritePlace on alias_place must invalidate within-block reuse"
    );
}

#[test]
fn forward_local_slot_loads_forwards_store_via_frame_address_and_address_offset() {
    let slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(1).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };
    let build = |with_partial_overwrite: bool| {
        let mut instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(11),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(22),
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            inst(
                3,
                SelectedInstructionKind::AddressOffset { byte_offset: 8 },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
        ];
        if with_partial_overwrite {
            instructions.push(inst(
                9,
                SelectedInstructionKind::Store {
                    byte_offset: 4,
                    byte_size: 4,
                },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ));
        }
        instructions.extend([
            inst(
                6,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                7,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                8,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 4, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Use),
                    op(2, 6, RegisterOperandAccess::Def),
                ],
            ),
        ]);
        let vregs = vec![
            vreg(
                0,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            vreg(
                1,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            vreg(
                3,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
            vreg(
                4,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(6),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
            vreg(
                5,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(7),
                    source_value: ValueId::new(6).unwrap(),
                },
            ),
            vreg(
                6,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(8),
                    source_value: ValueId::new(7).unwrap(),
                },
            ),
        ];
        make_view_function(instructions, vregs, Vec::new(), 6)
    };

    // Positive: both 8-byte Stores (at base+0 and AddressOffset(+8)) forward into Load64s.
    let mut positive = build(false);
    cleanup(&mut positive);
    let remaining_loads = positive.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        remaining_loads, 0,
        "both Load64s matching 8-byte Stores through FrameAddress/AddressOffset must forward"
    );

    // Negative: partial 4-byte Store at +4 overlaps [0, 8) (blocks first load) but leaves [8, 16) intact.
    let mut negative = build(true);
    cleanup(&mut negative);
    let neg_loads = negative.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        neg_loads, 1,
        "overlapping 4-byte Store at +4 must block forwarding at +0 while preserving forwarding at +8"
    );
}

#[test]
fn forward_local_slot_loads_forwards_across_single_pred_edge_and_blocks_join() {
    let slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(1).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };
    let build = |with_join: bool| {
        let entry_insts = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(99),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Use)],
            ),
        ];
        let target_insts = vec![
            inst(
                3,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                4,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(
                0,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            vreg(
                1,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
        ];
        let mut function = make_view_function(entry_insts, vregs, Vec::new(), 2);
        let ret_term = function.blocks[0].terminator.clone();
        let target_block = SelectedBlockId(1);
        let side_block = SelectedBlockId(2);
        if with_join {
            function.blocks[0].terminator = SelectedTerminator::ConditionalBranchZero {
                instruction: inst(
                    2,
                    SelectedInstructionKind::ConditionalBranchZero,
                    vec![op(0, 0, RegisterOperandAccess::Use)],
                ),
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: target_block,
                    source_target: BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: side_block,
                    source_target: BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            };
            function.blocks.push(SelectedBlock {
                id: target_block,
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: target_insts,
                terminator: ret_term,
            });
            function.blocks.push(SelectedBlock {
                id: side_block,
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: inst(5, SelectedInstructionKind::Jump, Vec::new()),
                    successor: selected_instructions::SelectedSuccessor {
                        role: selected_instructions::SelectedSuccessorRole::Semantic,
                        psi_edge: None,
                        block: target_block,
                        source_target: BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            });
        } else {
            function.blocks[0].terminator = SelectedTerminator::Jump {
                instruction: inst(2, SelectedInstructionKind::Jump, Vec::new()),
                successor: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: target_block,
                    source_target: BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            };
            function.blocks.push(SelectedBlock {
                id: target_block,
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: target_insts,
                terminator: ret_term,
            });
        }
        function
    };

    // Positive: single-predecessor Jump forwards Store64 into target block's Load64.
    let mut positive = build(false);
    cleanup(&mut positive);
    let pos_loads = positive.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        pos_loads, 0,
        "single-predecessor Jump must forward local Store64 into Load64"
    );

    // Negative: multi-predecessor join block must not forward predecessor's Store64.
    let mut negative = build(true);
    cleanup(&mut negative);
    let neg_loads = negative.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        neg_loads, 1,
        "multi-predecessor join block must not forward local Store64"
    );
}

#[test]
fn call_aggregate_allows_entry_descriptor_hoisting_and_param_store_preserves_local_forwarding() {
    // 1. CallAggregate is an internal Omega call and must not block entry-parameter
    //    view-descriptor hoisting.
    let place = PlaceId::new(1).unwrap();
    let entry_insts = vec![inst(
        0,
        SelectedInstructionKind::CopyI64,
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 1, RegisterOperandAccess::Def),
        ],
    )];
    let loop_insts = vec![
        inst(
            2,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            3,
            SelectedInstructionKind::CallAggregate {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(9).unwrap(),
                ),
            },
            Vec::new(),
        ),
        inst(
            4,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            5,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Use),
                op(2, 4, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let vregs = vec![
        vreg(
            0,
            VirtualRegisterOrigin::StructuralParameter {
                place,
                parameter_index: 0,
            },
        ),
        vreg(
            1,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(2).unwrap(),
            },
        ),
        vreg(
            2,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ValueId::new(3).unwrap(),
            },
        ),
        vreg(
            3,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(4),
                source_value: ValueId::new(4).unwrap(),
            },
        ),
        vreg(
            4,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(5),
                source_value: ValueId::new(5).unwrap(),
            },
        ),
    ];
    let accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(2),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 0,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(4),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
            place,
            role: SelectedMemoryAccessRole::ReadPlace,
            byte_offset: 0,
            byte_count: 8,
        },
    ];
    let mut hoist_fn = make_view_function(entry_insts, vregs, accesses, 4);
    let ret_term = hoist_fn.blocks[0].terminator.clone();
    let loop_block = SelectedBlockId(1);
    let exit_block = SelectedBlockId(2);
    hoist_fn.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: inst(1, SelectedInstructionKind::Jump, Vec::new()),
        successor: selected_instructions::SelectedSuccessor {
            role: selected_instructions::SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: loop_block,
            source_target: BlockId::new(2).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    hoist_fn.blocks.push(SelectedBlock {
        id: loop_block,
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: loop_insts,
        terminator: SelectedTerminator::ConditionalBranchZero {
            instruction: inst(
                6,
                SelectedInstructionKind::ConditionalBranchZero,
                vec![op(0, 4, RegisterOperandAccess::Use)],
            ),
            when_nonzero: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: loop_block,
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_zero: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: exit_block,
                source_target: BlockId::new(3).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    });
    hoist_fn.blocks.push(SelectedBlock {
        id: exit_block,
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: Vec::new(),
        terminator: ret_term,
    });
    cleanup(&mut hoist_fn);
    let entry_loads = hoist_fn.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    let loop_loads = hoist_fn.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    assert_eq!(
        entry_loads, 1,
        "CallAggregate must not prevent entry descriptor hoisting"
    );
    assert_eq!(
        loop_loads, 0,
        "both loop descriptor loads around CallAggregate must reuse entry load"
    );

    // 2. A Store through a caller-owned StructuralParameter pointer cannot alias
    //    a function-local stack slot, so forwarding survives across it.
    let slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(1).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };
    let insts = vec![
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(7),
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            3,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            4,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        ),
        // Write to caller-owned StructuralParameter v0 (cannot alias Local(slot)).
        inst(
            5,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            6,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            7,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Use),
            ],
        ),
    ];
    let fwd_vregs = vec![
        vreg(
            0,
            VirtualRegisterOrigin::StructuralParameter {
                place,
                parameter_index: 0,
            },
        ),
        vreg(
            1,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(2).unwrap(),
            },
        ),
        vreg(
            2,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(3).unwrap(),
            },
        ),
        vreg(
            3,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(4),
                source_value: ValueId::new(4).unwrap(),
            },
        ),
        vreg(
            4,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(6),
                source_value: ValueId::new(5).unwrap(),
            },
        ),
    ];
    let fwd_accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(5),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place,
            role: SelectedMemoryAccessRole::WritePlace,
            byte_offset: 0,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(7),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
            place,
            role: SelectedMemoryAccessRole::WritePlace,
            byte_offset: 8,
            byte_count: 8,
        },
    ];
    let mut fwd_fn = make_view_function(insts, fwd_vregs, fwd_accesses, 1);
    cleanup(&mut fwd_fn);
    let remaining_loads = fwd_fn.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        remaining_loads, 0,
        "Store through caller-owned StructuralParameter must not invalidate local-slot forwarding"
    );
}

#[test]
fn terminator_accepts_merged_provenance_rejects_operation_continuation() {
    use selected_instructions::{
        SelectedInstructionProvenance, SelectedSuccessor, SelectedSuccessorRole,
    };
    let op_id = OperationId::new(7).unwrap();
    let op_cont_jump = SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(99),
            kind: SelectedInstructionKind::Jump,
            constraint: RegisterConstraintKey::instruction(1),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::OperationContinuation { operation: op_id },
            psi_edge: None,
            block: SelectedBlockId(1),
            source_target: BlockId::new(1).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    assert!(
        !super::terminator_accepts_merged_provenance(&op_cont_jump),
        "OperationContinuation terminators must not accept merged provenance"
    );

    let semantic_jump = SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(100),
            kind: SelectedInstructionKind::Jump,
            constraint: RegisterConstraintKey::instruction(1),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(1).unwrap()),
            block: SelectedBlockId(1),
            source_target: BlockId::new(1).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    assert!(super::terminator_accepts_merged_provenance(&semantic_jump));
}

#[test]
fn cross_call_float_constant_reuse_respects_target_callee_saved_fp_abi() {
    use semantic_vocabulary::{IeeeFloatFormat, IntegerValue, ScalarType};

    let build_fn = || {
        let bits = 0x3fc0_0000_0000_0000u128; // 0.125f64
        let fp_class = RegisterClassId(1);
        let mk_fp_vreg = |id: u32, inst_id: u32, val_id: u64| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            class: fp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(inst_id),
                source_value: ValueId::new(val_id).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let insts = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(bits),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::BitsToFloat64,
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                2,
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(2).unwrap(),
                    ),
                },
                Vec::new(),
            ),
            inst(
                3,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(bits),
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            inst(
                4,
                SelectedInstructionKind::BitsToFloat64,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Float64ToBits,
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                6,
                SelectedInstructionKind::Float64ToBits,
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(
                0,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            mk_fp_vreg(1, 1, 2),
            vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            mk_fp_vreg(3, 4, 4),
            vreg(
                4,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(5),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
            vreg(
                5,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(6),
                    source_value: ValueId::new(6).unwrap(),
                },
            ),
        ];
        make_view_function(insts, vregs, Vec::new(), 1)
    };

    // Windows x64 (`Coff`) has 10 callee-saved XMMs -> collapses the second
    // `MaterializeI64` + `BitsToFloat64` across the call and deletes the dead `MaterializeI64`.
    let mut win64_fn = build_fn();
    super::cleanup(
        &mut win64_fn,
        Some(target::NativeTarget::windows_x64()),
        None,
    );
    let win64_convs = win64_fn.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::BitsToFloat64))
        .count();
    let win64_mats = win64_fn.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::MaterializeI64 { .. }))
        .count();
    assert_eq!(
        win64_convs, 1,
        "Win64 should reuse float constant across call"
    );
    assert_eq!(
        win64_mats, 1,
        "Win64 should delete dead MaterializeI64 after float constant reuse"
    );

    // System V x86-64 (`Elf`) has 0 callee-saved XMMs -> must NOT extend across calls.
    let mut linux_fn = build_fn();
    super::cleanup(&mut linux_fn, Some(target::NativeTarget::linux_x64()), None);
    let linux_convs = linux_fn.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::BitsToFloat64))
        .count();
    assert_eq!(
        linux_convs, 2,
        "System V x86-64 must not extend float constants across calls"
    );
}

#[test]
fn hoist_loop_float_constants_hoists_into_jump_preheader_when_abi_allows() {
    use semantic_vocabulary::{IeeeFloatFormat, IntegerValue, ScalarType};

    let make_succ = |target: u32, src_block: u64| selected_instructions::SelectedSuccessor {
        role: selected_instructions::SelectedSuccessorRole::Semantic,
        psi_edge: None,
        block: SelectedBlockId(target),
        source_target: BlockId::new(src_block).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    let build_loop_fn = || {
        let bits = 0x3fd0_0000_0000_0000u128; // 0.25f64
        let fp_class = RegisterClassId(1);
        let vregs = vec![
            vreg(
                0,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
                class: fp_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(2).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
        ];
        // Block 0 (preheader): Jump -> Block 1
        // Block 1 (loop header + self-loop): MaterializeI64 + BitsToFloat64 + CallUnit + Float64ToBits; branch back to 1 or exit to 2
        // Block 2 (exit): Return
        let mut func = make_view_function(Vec::new(), vregs, Vec::new(), 2);
        func.blocks[0].instructions.clear();
        let mut ret_term = func.blocks[0].terminator.clone();
        selected_instructions::terminator_instruction_mut(&mut ret_term).id =
            SelectedInstructionId(6);
        func.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: inst(0, SelectedInstructionKind::Jump, Vec::new()),
            successor: make_succ(1, 2),
        };
        func.blocks.push(SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![
                inst(
                    1,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(bits),
                    },
                    vec![op(0, 0, RegisterOperandAccess::Def)],
                ),
                inst(
                    2,
                    SelectedInstructionKind::BitsToFloat64,
                    vec![
                        op(0, 0, RegisterOperandAccess::Use),
                        op(1, 1, RegisterOperandAccess::Def),
                    ],
                ),
                inst(
                    3,
                    SelectedInstructionKind::CallUnit {
                        target: selected_instructions::SelectedCallTarget::Machine(
                            MachineId::new(2).unwrap(),
                        ),
                    },
                    Vec::new(),
                ),
                inst(
                    4,
                    SelectedInstructionKind::Float64ToBits,
                    vec![
                        op(0, 1, RegisterOperandAccess::Use),
                        op(1, 2, RegisterOperandAccess::Def),
                    ],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: inst(
                    5,
                    SelectedInstructionKind::ConditionalBranchZero,
                    vec![op(0, 2, RegisterOperandAccess::Use)],
                ),
                when_nonzero: make_succ(1, 2),
                when_zero: make_succ(2, 3),
            },
        });
        func.blocks.push(SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term,
        });
        func
    };

    // Win64 hoists the `MaterializeI64 + BitsToFloat64` pair into block 0 (preheader).
    let mut win64_fn = build_loop_fn();
    super::cleanup(
        &mut win64_fn,
        Some(target::NativeTarget::windows_x64()),
        None,
    );
    assert!(
        win64_fn.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::BitsToFloat64)),
        "Win64 should hoist float constant into unique Jump preheader"
    );
    assert!(
        !win64_fn.blocks[1]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::BitsToFloat64)),
        "Win64 loop body should no longer materialize hoisted float constant"
    );

    // System V x86-64 must NOT hoist across a call-containing loop.
    let mut linux_fn = build_loop_fn();
    super::cleanup(&mut linux_fn, Some(target::NativeTarget::linux_x64()), None);
    assert!(
        linux_fn.blocks[0].instructions.is_empty(),
        "System V x86-64 must not hoist float constants out of call-containing loops"
    );
}

#[test]
fn cfg_dominators_csr_tracks_multi_edges_dom_children_and_loop_presence() {
    let make_succ = |target: u32, src_block: u64| selected_instructions::SelectedSuccessor {
        role: selected_instructions::SelectedSuccessorRole::Semantic,
        psi_edge: None,
        block: SelectedBlockId(target),
        source_target: BlockId::new(src_block).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    // Acyclic CFG where B0 has two branch arms targeting the SAME block B1
    // (testing deduplicated CSR `preds`/`succs` vs raw `edge_pred_counts`).
    let mut acyclic = make_view_function(
        Vec::new(),
        vec![vreg(
            0,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(1).unwrap(),
            },
        )],
        Vec::new(),
        2,
    );
    let ret_term = acyclic.blocks[0].terminator.clone();
    acyclic.blocks[0].instructions.clear();
    acyclic.blocks[0].terminator = SelectedTerminator::ConditionalBranchZero {
        instruction: inst(
            1,
            SelectedInstructionKind::ConditionalBranchZero,
            vec![op(0, 0, RegisterOperandAccess::Use)],
        ),
        when_nonzero: make_succ(1, 2),
        when_zero: make_succ(1, 2),
    };
    acyclic.blocks.push(SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: Vec::new(),
        terminator: ret_term.clone(),
    });

    let acyclic_cfg = super::CfgDominators::compute(&acyclic);
    assert_eq!(acyclic_cfg.entry_idx, Some(0));
    assert!(!acyclic_cfg.entry_has_preds);
    assert!(!acyclic_cfg.has_any_loop);
    assert_eq!(acyclic_cfg.succs(0), &[1]);
    assert_eq!(acyclic_cfg.preds(1), &[0]);
    assert_eq!(
        (0..acyclic_cfg.block_count())
            .map(|idx| acyclic_cfg.edge_pred_count(idx))
            .collect::<Vec<_>>(),
        vec![0, 2]
    );
    assert_eq!(acyclic_cfg.dom_children(0), &[1]);
    assert_eq!(acyclic_cfg.dom_children(1), &[] as &[u32]);
    assert_eq!(super::entry_block_without_predecessors(&acyclic), Some(0));

    // Add a backedge from B1 -> B0 so entry now has a predecessor and a loop.
    acyclic.blocks[1].terminator = SelectedTerminator::ConditionalBranchZero {
        instruction: inst(
            2,
            SelectedInstructionKind::ConditionalBranchZero,
            vec![op(0, 0, RegisterOperandAccess::Use)],
        ),
        when_nonzero: make_succ(0, 1),
        when_zero: make_succ(2, 3),
    };
    acyclic.blocks.push(SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: Vec::new(),
        terminator: ret_term,
    });

    let cyclic_cfg = super::CfgDominators::compute(&acyclic);
    assert!(cyclic_cfg.entry_has_preds);
    assert!(cyclic_cfg.has_any_loop);
    assert!(cyclic_cfg.in_loop(0) && cyclic_cfg.in_loop(1) && !cyclic_cfg.in_loop(2));
    assert_eq!(super::entry_block_without_predecessors(&acyclic), None);
}

#[test]
fn hoist_loop_float_constants_multi_word_bitset_liveness_and_dedup() {
    use semantic_vocabulary::{IeeeFloatFormat, ScalarType};

    let make_succ = |target: u32, src_block: u64| selected_instructions::SelectedSuccessor {
        role: selected_instructions::SelectedSuccessorRole::Semantic,
        psi_edge: None,
        block: SelectedBlockId(target),
        source_target: BlockId::new(src_block).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    // Create > 64 FP virtual registers in one loop so the bitset liveness path
    // exercises multi-word (`word_count >= 2`) bit operations while keeping peak
    // live FP count small (each temporary dies immediately after use), plus two
    // duplicate float constant materializations to exercise linear compaction.
    let fp_class = RegisterClassId(1);
    let mut vregs: Vec<VirtualRegister> = Vec::new();
    let mut loop_insts: Vec<SelectedInstruction> = Vec::new();
    let mut next_inst_id = 1u32;

    let push_fp_vreg = |vregs: &mut Vec<VirtualRegister>, inst_id: u32| -> u32 {
        let id = vregs.len() as u32;
        vregs.push(VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            class: fp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(inst_id),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        id
    };

    // Seed 70 short-lived FP constants (distinct bits, only 1 live at a time except the
    // two duplicates of `0x3ff0_0000_0000_0000` which we want hoisted and deduplicated).
    let hot_bits = 0x3ff0_0000_0000_0000u64;
    let mut cond_gpr = 0u32;
    for pair_idx in 0u64..70 {
        let bits = if pair_idx == 0 || pair_idx == 69 {
            hot_bits
        } else {
            0x4000_0000_0000_0000u64 + pair_idx
        };
        let mat_id = next_inst_id;
        next_inst_id += 1;
        let fp_reg = push_fp_vreg(&mut vregs, mat_id);
        loop_insts.push(inst(
            mat_id,
            SelectedInstructionKind::MaterializeScalarFloatImmediate {
                format: IeeeFloatFormat::Binary64,
                bits,
            },
            vec![op(0, fp_reg, RegisterOperandAccess::Def)],
        ));

        let to_bits_id = next_inst_id;
        next_inst_id += 1;
        let gpr_reg = vregs.len() as u32;
        vregs.push(vreg(
            gpr_reg,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(to_bits_id),
                source_value: ValueId::new(u64::from(gpr_reg) + 1).unwrap(),
            },
        ));
        loop_insts.push(inst(
            to_bits_id,
            SelectedInstructionKind::Float64ToBits,
            vec![
                op(0, fp_reg, RegisterOperandAccess::Use),
                op(1, gpr_reg, RegisterOperandAccess::Def),
            ],
        ));
        cond_gpr = gpr_reg;
    }

    let term_id = next_inst_id;
    let ret_id = next_inst_id + 1;
    let mut func = make_view_function(Vec::new(), vregs, Vec::new(), 2);
    func.blocks[0].instructions.clear();
    let mut ret_term = func.blocks[0].terminator.clone();
    selected_instructions::terminator_instruction_mut(&mut ret_term).id =
        SelectedInstructionId(ret_id);
    func.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: inst(0, SelectedInstructionKind::Jump, Vec::new()),
        successor: make_succ(1, 2),
    };
    func.blocks.push(SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: loop_insts,
        terminator: SelectedTerminator::ConditionalBranchZero {
            instruction: inst(
                term_id,
                SelectedInstructionKind::ConditionalBranchZero,
                vec![op(0, cond_gpr, RegisterOperandAccess::Use)],
            ),
            when_nonzero: make_succ(1, 2),
            when_zero: make_succ(2, 3),
        },
    });
    func.blocks.push(SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: Vec::new(),
        terminator: ret_term,
    });

    let mut shared_cfg = None;
    let mut reusable_cfg = None;
    let mut cfg_scratch = super::dominators_and_mutability::CfgDomScratch::default();
    let changed = super::float_constant_hoist::hoist_loop_float_constants(
        &mut func,
        8,
        &mut shared_cfg,
        &mut reusable_cfg,
        &mut cfg_scratch,
        &[],
    );
    assert!(
        changed,
        "multi-word bitset liveness should still hoist up to budget=4"
    );
    assert_eq!(
        func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(
                i.kind,
                SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
            ))
            .count(),
        4,
        "preheader should receive 4 distinct hoisted float constants"
    );
    // The 4 hoisted constants plus the 1 deduplicated copy of `hot_bits` (5 total)
    // should be removed from block 1, leaving 65 `MaterializeScalarFloatImmediate`s.
    assert_eq!(
        func.blocks[1]
            .instructions
            .iter()
            .filter(|i| matches!(
                i.kind,
                SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
            ))
            .count(),
        65,
        "loop block should compact out all 4 hoisted constants plus the deduplicated copy"
    );
}

#[test]
fn register_usage_counts_entry_defs_and_spill_address_uses() {
    // v0: pure EntryParameter (1 entry def, 0 inst defs) -> SSA, not edge-only.
    // v1: EntryParameter overwritten once by CopyI64 (1 entry def + 1 inst def = 2) -> NOT SSA.
    // v2: InstructionResult defined by CopyI64, no operand uses, but referenced by v3's SpillAddress -> uses_of(v2) > 0, kept alive by cleanup.
    let vregs = vec![
        vreg(
            0,
            VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
        ),
        vreg(
            1,
            VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
        ),
        vreg(
            2,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(3).unwrap(),
            },
        ),
        vreg(
            3,
            VirtualRegisterOrigin::SpillAddress {
                instruction: SelectedInstructionId(0),
                register: VirtualRegisterId(2),
            },
        ),
    ];
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            1,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let mut func = make_view_function(instructions, vregs, Vec::new(), 0);
    let usage = super::RegisterUsage::new(&func);
    assert!(usage.is_ssa_value(VirtualRegisterId(0)));
    assert!(!usage.is_edge_only_parameter(VirtualRegisterId(0)));
    assert!(
        !usage.is_ssa_value(VirtualRegisterId(1)),
        "entry-defined register overwritten by an instruction has two defs and must not be SSA"
    );
    assert!(
        usage.uses_of(VirtualRegisterId(2)) >= 1,
        "SpillAddress target must be counted as used"
    );

    // Dead-copy cleanup must keep the SpillAddress-referenced CopyI64 (def of v2).
    cleanup(&mut func);
    assert!(
        func.blocks[0].instructions.iter().any(|i| {
            i.kind == SelectedInstructionKind::CopyI64
                && i.operands
                    .get(1)
                    .is_some_and(|o| o.virtual_register == VirtualRegisterId(2))
        }),
        "cleanup must preserve CopyI64 whose destination is referenced by SpillAddress"
    );
}

#[test]
fn reuse_pure_expressions_and_dead_cleanup_guard_inlined_obligations_barriers_and_settlements() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use optimization_core::AcceptedObligationFactIdentity;
    use selected_instructions::{
        SelectedBoundarySettlement, SelectedBoundarySettlementPayload, terminator_instruction,
        terminator_instruction_mut,
    };
    use semantic_vocabulary::{BoundaryMachineId, EdgeId, ObligationId, OperationId};

    let sample_settlement = |instruction_index: u32| SelectedBoundarySettlement {
        block: SelectedBlockId(0),
        instruction_index,
        settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
            edge: EdgeId::new(10).unwrap(),
            execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
            ),
            boundary: BoundaryMachineId::new(1).unwrap(),
            source: ValueId::new(1).unwrap(),
        },
    };

    let build_cse_fn = |with_trap_after_second: bool| {
        let vregs = vec![
            vreg(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            vreg(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            vreg(
                3,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
            vreg(
                4,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
        ];
        let mut instructions = vec![
            inst(
                0,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                    op(2, 2, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                1,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                    op(2, 3, RegisterOperandAccess::Def),
                ],
            ),
        ];
        if with_trap_after_second {
            instructions.push(inst(
                2,
                SelectedInstructionKind::ExactRemainderI64 {
                    obligation: ObligationId::new(1).unwrap(),
                    accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
                },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                    op(2, 4, RegisterOperandAccess::Def),
                ],
            ));
        } else {
            instructions.push(inst(
                2,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                    op(2, 4, RegisterOperandAccess::Def),
                ],
            ));
        }
        make_view_function(instructions, vregs, Vec::new(), 4)
    };

    // 1. Positive: pure expression reuse preserves inlined_obligations on both deleted inst and terminator, and sums work.
    let mut ok_fn = build_cse_fn(false);
    let op1 = OperationId::new(1).unwrap();
    ok_fn.blocks[0].instructions[1]
        .provenance
        .operations
        .push(op1);
    ok_fn.blocks[0].instructions[1]
        .provenance
        .work
        .push(WorkSettlement {
            site: PsiProvenance::Operation(op1),
            units: 2,
        });
    ok_fn.blocks[0].instructions[1]
        .provenance
        .push_inlined_obligation(MachineId::new(3).unwrap(), ObligationId::new(7).unwrap());
    let term_prov = &mut terminator_instruction_mut(&mut ok_fn.blocks[0].terminator).provenance;
    term_prov.operations.push(op1);
    term_prov.work.push(WorkSettlement {
        site: PsiProvenance::Operation(op1),
        units: 4,
    });
    term_prov.push_inlined_obligation(MachineId::new(5).unwrap(), ObligationId::new(9).unwrap());
    let mut cfg = None;
    assert!(super::pure_cse::reuse_pure_expressions(
        &mut ok_fn,
        8,
        &mut cfg,
        &mut super::CleanupIndexPool::default(),
        &[]
    ));
    assert_eq!(ok_fn.blocks[0].instructions.len(), 3);
    let term = terminator_instruction(&ok_fn.blocks[0].terminator);
    assert!(term.provenance.work_settles_only_claimed_sites());
    assert_eq!(term.provenance.work.len(), 1);
    assert_eq!(term.provenance.work[0].units, 6);
    assert_eq!(term.provenance.inlined_obligations().len(), 2);

    // 2. Negative: reused expression with inlined obligation must not sink past trapping ExactRemainderI64.
    let mut trap_fn = build_cse_fn(true);
    trap_fn.blocks[0].instructions[1]
        .provenance
        .push_inlined_obligation(MachineId::new(3).unwrap(), ObligationId::new(7).unwrap());
    let mut cfg = None;
    assert!(!super::pure_cse::reuse_pure_expressions(
        &mut trap_fn,
        8,
        &mut cfg,
        &mut super::CleanupIndexPool::default(),
        &[]
    ));
    assert_eq!(trap_fn.blocks[0].instructions.len(), 4);

    // 3. Negative: reused expression anchored by boundary_settlement must not be deleted.
    let mut settled_fn = build_cse_fn(false);
    std::sync::Arc::make_mut(&mut settled_fn.contracts)
        .boundary_settlements
        .push(sample_settlement(1));
    let mut cfg = None;
    assert!(!super::pure_cse::reuse_pure_expressions(
        &mut settled_fn,
        8,
        &mut cfg,
        &mut super::CleanupIndexPool::default(),
        &[]
    ));
    assert_eq!(settled_fn.blocks[0].instructions.len(), 4);

    // 4. Negative: reused expression with unclaimed work settlement site must not be deleted.
    let mut unclaimed_fn = build_cse_fn(false);
    unclaimed_fn.blocks[0].instructions[1]
        .provenance
        .work
        .push(WorkSettlement {
            site: PsiProvenance::Operation(OperationId::new(99).unwrap()),
            units: 1,
        });
    let mut cfg = None;
    assert!(!super::pure_cse::reuse_pure_expressions(
        &mut unclaimed_fn,
        8,
        &mut cfg,
        &mut super::CleanupIndexPool::default(),
        &[]
    ));
    assert_eq!(unclaimed_fn.blocks[0].instructions.len(), 4);

    // 5. Negative: dead CopyI64 carrying inlined_obligation must NOT be deleted by cleanup.
    let vregs = vec![
        vreg(
            0,
            VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
        ),
        vreg(
            1,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(2).unwrap(),
            },
        ),
    ];
    let mut dead_copy = inst(
        0,
        SelectedInstructionKind::CopyI64,
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 1, RegisterOperandAccess::Def),
        ],
    );
    dead_copy
        .provenance
        .push_inlined_obligation(MachineId::new(3).unwrap(), ObligationId::new(7).unwrap());
    let mut copy_fn = make_view_function(vec![dead_copy], vregs, Vec::new(), 0);
    cleanup(&mut copy_fn);
    assert_eq!(copy_fn.blocks[0].instructions.len(), 2);
}

#[test]
fn local_slot_forwarding_and_dse_guard_obligation_roles_and_inlined_obligations() {
    use optimization_core::AcceptedObligationFactIdentity;
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedLocalStorageSlot, SelectedMemoryAccess,
        SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
    };
    use semantic_vocabulary::{ObligationId, OperationId, PlaceId};

    let slot = LocalStorageSlotId::Structural {
        place: PlaceId::new(1).unwrap(),
        operation: OperationId::new(1).unwrap(),
    };
    let vregs = vec![
        vreg(
            0,
            VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
        ),
        vreg(
            1,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(2).unwrap(),
            },
        ),
        vreg(
            2,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ValueId::new(3).unwrap(),
            },
        ),
    ];
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 0, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            2,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(0),
            place: PlaceId::new(1).unwrap(),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            role: SelectedMemoryAccessRole::AddressLocal { slot },
            byte_offset: 0,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(1),
            place: PlaceId::new(1).unwrap(),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
            role: SelectedMemoryAccessRole::WriteElementView {
                index: ValueId::new(1).unwrap(),
                length: ValueId::new(2).unwrap(),
                obligation: ObligationId::new(1).unwrap(),
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
            },
            byte_offset: 0,
            byte_count: 8,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(2),
            place: PlaceId::new(1).unwrap(),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
            role: SelectedMemoryAccessRole::ReadElementView {
                index: ValueId::new(1).unwrap(),
                length: ValueId::new(2).unwrap(),
                obligation: ObligationId::new(2).unwrap(),
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([2; 32]),
            },
            byte_offset: 0,
            byte_count: 8,
        },
    ];
    let mut func = make_view_function(instructions, vregs, accesses, 2);
    std::sync::Arc::make_mut(&mut func.contracts)
        .local_storage_slots
        .push(SelectedLocalStorageSlot {
            id: slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        });

    let mut cfg = None;
    assert!(!super::local_slot_forwarding::forward_local_slot_loads(
        &mut func, &mut cfg
    ));
    assert!(
        !super::local_slot_forwarding::eliminate_dead_local_slot_stores(
            &mut func,
            cfg.as_ref(),
            &[],
        )
    );
    assert_eq!(func.blocks[0].instructions.len(), 4);
}

#[test]
fn plain_store_without_write_memory_role_conservatively_invalidates_descriptor_reuse() {
    let place = PlaceId::new(1).unwrap();
    let vregs = vec![
        vreg(
            0,
            VirtualRegisterOrigin::StructuralParameter {
                parameter_index: 0,
                place,
            },
        ),
        vreg(
            1,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(1).unwrap(),
            },
        ),
        vreg(
            2,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ValueId::new(2).unwrap(),
            },
        ),
        vreg(
            3,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(3),
                source_value: ValueId::new(3).unwrap(),
            },
        ),
    ];
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            1,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            2,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            3,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
                op(2, 3, RegisterOperandAccess::Def),
            ],
        ),
    ];
    // Store instruction 1 only carries a ReadPlace row and no Write* row: must
    // be treated as an opaque write, not as writing nothing.
    let accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(0),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place,
            byte_offset: 8,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(1),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
            place,
            byte_offset: 8,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(2),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
            place,
            byte_offset: 8,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        },
    ];
    let mut func = make_view_function(instructions, vregs, accesses, 3);
    cleanup(&mut func);
    let load_count = func.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        load_count, 2,
        "Store without any explicit Write* memory access role must conservatively invalidate cached descriptor loads"
    );
}

#[test]
fn pure_expr_cse_rejects_early_clobber_and_preserves_operation_continuation_provenance() {
    use selected_instructions::{
        SelectedInstructionProvenance, SelectedInstructionProvenanceData, SelectedSuccessor,
        SelectedSuccessorRole,
    };

    let make_add_fn = |early_clobber_second: bool, op_continuation_with_prov: bool| {
        let vregs = vec![
            vreg(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            vreg(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 1,
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            vreg(
                3,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
            vreg(
                4,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
        ];
        let mut second_dst = op(2, 3, RegisterOperandAccess::Def);
        second_dst.early_clobber = early_clobber_second;
        let mut second_add = inst(
            1,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
                second_dst,
            ],
        );
        if op_continuation_with_prov {
            second_add.provenance =
                SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                    operations: vec![OperationId::new(9).unwrap()],
                    values: vec![ValueId::new(4).unwrap()],
                    ..Default::default()
                });
        }
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                    op(2, 2, RegisterOperandAccess::Def),
                ],
            ),
            second_add,
            inst(
                2,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                    op(2, 4, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 4);
        if op_continuation_with_prov {
            func.blocks[0].terminator = SelectedTerminator::Jump {
                instruction: inst(99, SelectedInstructionKind::Jump, Vec::new()),
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::OperationContinuation {
                        operation: OperationId::new(10).unwrap(),
                    },
                    psi_edge: None,
                    block: SelectedBlockId(0),
                    source_target: BlockId::new(1).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            };
        }
        func
    };

    // Baseline: both identical adds deduplicate.
    let mut baseline = make_add_fn(false, false);
    cleanup(&mut baseline);
    assert_eq!(
        baseline.blocks[0]
            .instructions
            .iter()
            .filter(|i| i.kind == SelectedInstructionKind::WrappingAddI64)
            .count(),
        2
    );

    // Early-clobber def must NOT be deduplicated.
    let mut with_ec = make_add_fn(true, false);
    cleanup(&mut with_ec);
    assert_eq!(
        with_ec.blocks[0]
            .instructions
            .iter()
            .filter(|i| i.kind == SelectedInstructionKind::WrappingAddI64)
            .count(),
        3
    );

    // OperationContinuation block with non-empty operations/values provenance must NOT drop it.
    let mut with_op_cont = make_add_fn(false, true);
    cleanup(&mut with_op_cont);
    assert_eq!(
        with_op_cont.blocks[0]
            .instructions
            .iter()
            .filter(|i| i.kind == SelectedInstructionKind::WrappingAddI64)
            .count(),
        3
    );
}

#[test]
fn dead_view_descriptor_load_preserves_work_on_terminator_across_total_obligation_inst() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use semantic_vocabulary::ObligationId;

    let op_dead = OperationId::new(401).unwrap();
    let op_mid = OperationId::new(402).unwrap();
    let mut dead_load = inst(
        1,
        SelectedInstructionKind::Load64 { byte_offset: 0 },
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 1, RegisterOperandAccess::Def),
        ],
    );
    dead_load.provenance.operations.push(op_dead);
    dead_load.provenance.work.push(WorkSettlement {
        site: PsiProvenance::Operation(op_dead),
        units: 2,
    });
    let mut mid_add = inst(
        2,
        SelectedInstructionKind::WrappingAddI64,
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 0, RegisterOperandAccess::Use),
            op(2, 2, RegisterOperandAccess::Def),
        ],
    );
    mid_add.provenance.operations.push(op_mid);
    mid_add
        .provenance
        .obligations
        .push(ObligationId::new(11).unwrap());
    mid_add.provenance.work.push(WorkSettlement {
        site: PsiProvenance::Operation(op_mid),
        units: 1,
    });
    let vregs = vec![
        vreg(
            0,
            VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
        ),
        vreg(
            1,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(2).unwrap(),
            },
        ),
        vreg(
            2,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ValueId::new(3).unwrap(),
            },
        ),
    ];
    let accesses = vec![SelectedMemoryAccess {
        instruction: SelectedInstructionId(1),
        origin: SelectedMemoryAccessOrigin::Operation(op_dead),
        role: SelectedMemoryAccessRole::ReadPlace,
        place: PlaceId::new(1).unwrap(),
        byte_offset: 0,
        byte_count: 8,
    }];
    let mut function = make_view_function(vec![dead_load, mid_add], vregs, accesses, 2);
    cleanup(&mut function);
    assert!(
        !function.blocks[0]
            .instructions
            .iter()
            .any(|row| matches!(row.kind, SelectedInstructionKind::Load64 { .. })),
        "dead work-bearing view-descriptor Load64 should be deleted when work can move to terminator"
    );
    let term = selected_instructions::terminator_instruction(&function.blocks[0].terminator);
    assert!(term.provenance.work_settles_only_claimed_sites());
    assert_eq!(term.provenance.work.len(), 1);
    assert_eq!(
        term.provenance.work[0].site,
        PsiProvenance::Operation(op_dead)
    );
    assert_eq!(term.provenance.work[0].units, 2);
}

#[test]
fn pure_cse_does_not_reuse_edge_transported_argument_across_edge() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedSuccessor, SelectedSuccessorRole,
        SelectedValueBinding, SelectedValueTransport,
    };
    use semantic_vocabulary::{BlockId, EdgeId, IntegerValue};
    use target_vocabulary::ValueBinding;

    let target_block = BlockId::new(2).unwrap();
    let vregs = vec![
        vreg(
            0,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(1).unwrap(),
            },
        ),
        vreg(
            1,
            VirtualRegisterOrigin::BlockParameter {
                block: SelectedBlockId(1),
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 0,
            },
        ),
        vreg(
            2,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(3).unwrap(),
            },
        ),
        vreg(
            3,
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ValueId::new(4).unwrap(),
            },
        ),
    ];
    let block0_insts = vec![inst(
        0,
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(42),
        },
        vec![op(0, 0, RegisterOperandAccess::Def)],
    )];
    let block1_insts = vec![
        inst(
            1,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(42),
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
                op(2, 3, RegisterOperandAccess::Def),
            ],
        ),
    ];

    let mut func = make_view_function(block1_insts, vregs, Vec::new(), 3);
    let return_term = func.blocks[0].terminator.clone();
    let b1_insts = std::mem::take(&mut func.blocks[0].instructions);
    func.blocks[0].instructions = block0_insts;
    func.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: inst(90, SelectedInstructionKind::Jump, Vec::new()),
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(28).unwrap()),
            block: SelectedBlockId(1),
            source_target: target_block,
            bindings: vec![SelectedValueBinding {
                semantic: ValueBinding {
                    parameter: ValueId::new(2).unwrap(),
                    argument: ValueId::new(1).unwrap(),
                    scalar_type: ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            64,
                        )
                        .unwrap(),
                    ),
                },
                transport: SelectedValueTransport::Registers {
                    argument: VirtualRegisterId(0),
                    parameter: VirtualRegisterId(1),
                },
            }],
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    func.blocks.push(SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(target_block),
        instructions: b1_insts,
        terminator: return_term,
    });

    cleanup(&mut func);
    assert!(
        func.blocks[1]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::MaterializeI64 { .. })),
        "pure CSE must not reuse edge-transported argument v0 across edge 0->1 where parameter v1 is live"
    );
    let add = func.blocks[1]
        .instructions
        .iter()
        .find(|i| i.kind == SelectedInstructionKind::WrappingAddI64)
        .expect("consumer add must remain");
    assert_ne!(
        add.operands[1].virtual_register,
        VirtualRegisterId(0),
        "v0 must not be substituted into block 1 alongside tied parameter v1"
    );
}
