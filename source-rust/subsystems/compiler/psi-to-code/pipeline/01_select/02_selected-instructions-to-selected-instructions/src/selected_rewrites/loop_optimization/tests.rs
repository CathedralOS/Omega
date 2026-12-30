use std::sync::Arc;

use register_environment::baseline_target_register_environment;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedFunction,
    SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedInvariantScratch, SelectedOperand, SelectedSuccessor,
    SelectedSuccessorRole, SelectedTerminator, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin, verify_selected_function_invariants_with_scratch,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, MachineId, PlaceId, ScalarType, StructuralTypeId,
    ValueId,
};
use target::NativeTarget;
use target_vocabulary::{
    LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
    TerminalPsiProvenance,
};
use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};

use super::{
    LoopFeatureAvailability, optimize_function_loops, optimize_function_loops_with_policies,
    optimize_function_loops_with_versioning,
};

fn u64_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"))
}

fn u128_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).expect("u128"))
}

fn make_structural_param(
    place_id: u64,
    position: u32,
    access: StructuralAccess,
    ty_id: u64,
) -> LegalizedCallUnitParameter {
    let place = PlaceId::new(place_id).unwrap();
    let structural_type = StructuralTypeId::new(ty_id).unwrap();
    let shape = calling_conventions::ValueShape::for_integer(
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
    )
    .unwrap();
    LegalizedCallUnitParameter {
        semantic: StructuralParameterDeclaration {
            place,
            position,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        },
        target: TargetStructuralParameter {
            place,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access,
            projected_qualifications: std::sync::Arc::from([]),
            shape,
            placement: calling_conventions::ValuePlacement {
                shape,
                locations: Vec::new(),
            },
        },
    }
}

fn disjoint_contract() -> LegalizedStructuralContract {
    LegalizedStructuralContract {
        result: None,
        structural_types: Default::default(),
        parameters: std::sync::Arc::from([
            make_structural_param(1, 0, StructuralAccess::MutableBorrow, 1),
            make_structural_param(2, 1, StructuralAccess::SharedBorrow, 2),
            make_structural_param(3, 2, StructuralAccess::SharedBorrow, 2),
        ]),
        structural_places: std::sync::Arc::from([]),
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
    }
}

fn inst(
    id: u32,
    kind: SelectedInstructionKind,
    key: register_model::RegisterConstraintKey,
    registers: &[VirtualRegisterId],
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> SelectedInstruction {
    let row = environment.constraint(key).expect("constraint row");
    assert_eq!(row.operands.len(), registers.len());
    let operands = row
        .operands
        .iter()
        .zip(registers.iter())
        .enumerate()
        .map(
            |(index, (row_operand, &virtual_register))| SelectedOperand {
                operand: index as u16,
                virtual_register,
                access: row_operand.access,
                class: row_operand.class,
                fixed_view: row_operand.fixed_view,
                tied_to: row_operand.tied_to,
                early_clobber: row_operand.early_clobber,
            },
        )
        .collect();
    SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands,
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    }
}

fn edge(block: u32) -> SelectedSuccessor {
    SelectedSuccessor {
        block: SelectedBlockId(block),
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(1).unwrap()),
        source_target: BlockId::new(u64::from(block) + 1).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    }
}

/// Build a canonical counted 128- or 256-bit vector add loop (`dst[i..i+4] = a[i..i+4] + b[i..i+4]`,
/// `scale` bytes per index, `step` index increment per iteration).
pub(super) fn build_128b_loop_function_for_tests(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    constant_bound: Option<u64>,
    scale: u8,
    step: u64,
    op_kind: SelectedInstructionKind,
    op_key: register_model::RegisterConstraintKey,
) -> SelectedFunction {
    build_vector_loop_function(environment, constant_bound, scale, step, op_kind, op_key)
}

fn build_vector_loop_function(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    constant_bound: Option<u64>,
    scale: u8,
    step: u64,
    op_kind: SelectedInstructionKind,
    op_key: register_model::RegisterConstraintKey,
) -> SelectedFunction {
    let keys = environment.selected_keys();
    let gpr_class = environment.constraint(keys.add_i64).unwrap().operands[0].class;
    use selected_instructions::SelectedInstructionKind as Kind;
    let (load, store, load_key, store_key, vector_type) =
        if op_kind.vector_metadata().is_some_and(|metadata| {
            metadata.width_bits == selected_instructions::VectorWidthBits::Bits256
        }) {
            (
                Kind::PackedLoad256Indexed {
                    byte_offset: 0,
                    scale,
                },
                Kind::PackedStore256Indexed {
                    byte_offset: 0,
                    scale,
                },
                keys.packed_load_256_indexed.unwrap(),
                keys.packed_store_256_indexed.unwrap(),
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).unwrap()),
            )
        } else {
            (
                Kind::PackedLoad128Indexed {
                    byte_offset: 0,
                    scale,
                },
                Kind::PackedStore128Indexed {
                    byte_offset: 0,
                    scale,
                },
                keys.packed_load32_indexed.unwrap(),
                keys.packed_store32_indexed.unwrap(),
                u128_type(),
            )
        };
    let vector_class = environment.constraint(load_key).unwrap().operands[2].class;

    let destination_pointer = VirtualRegisterId(0);
    let source_a_pointer = VirtualRegisterId(1);
    let source_b_pointer = VirtualRegisterId(2);
    let limit_register = VirtualRegisterId(3);
    let iv_reg = VirtualRegisterId(4);
    let vec_a = VirtualRegisterId(5);
    let vec_b = VirtualRegisterId(6);
    let vec_sum = VirtualRegisterId(7);

    let virtual_registers = vec![
        VirtualRegister {
            id: destination_pointer,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: PlaceId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: source_a_pointer,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: PlaceId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: source_b_pointer,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: PlaceId::new(3).unwrap(),
                parameter_index: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: limit_register,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                parameter_index: 3,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: iv_reg,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_a,
            class: vector_class,
            scalar_type: vector_type,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(4),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_b,
            class: vector_class,
            scalar_type: vector_type,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(5),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_sum,
            class: vector_class,
            scalar_type: vector_type,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(6),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let preheader = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(0),
            },
            keys.materialize_i64,
            &[iv_reg],
            environment,
        )],
        terminator: SelectedTerminator::Jump {
            instruction: inst(
                1,
                SelectedInstructionKind::Jump,
                keys.jump,
                &[],
                environment,
            ),
            successor: edge(1),
        },
    };

    let header_compare = match constant_bound {
        Some(limit) => inst(
            2,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::unsigned(limit),
            },
            keys.compare_i64_immediate,
            &[iv_reg],
            environment,
        ),
        None => inst(
            2,
            SelectedInstructionKind::CompareI64,
            keys.compare_i64,
            &[iv_reg, limit_register],
            environment,
        ),
    };
    let header = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: vec![header_compare],
        terminator: SelectedTerminator::ConditionalBranchU64LessThan {
            instruction: inst(
                3,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
            ),
            when_less: edge(2),
            when_not_less: edge(3),
        },
    };

    let body = SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: vec![
            inst(
                4,
                load,
                load_key,
                &[source_a_pointer, iv_reg, vec_a],
                environment,
            ),
            inst(
                5,
                load,
                load_key,
                &[source_b_pointer, iv_reg, vec_b],
                environment,
            ),
            inst(6, op_kind, op_key, &[vec_a, vec_b, vec_sum], environment),
            inst(
                7,
                store,
                store_key,
                &[destination_pointer, iv_reg, vec_sum],
                environment,
            ),
            inst(
                8,
                SelectedInstructionKind::WrappingAddI64Immediate {
                    offset: i32::try_from(step).unwrap(),
                },
                keys.add_i64_immediate,
                &[iv_reg, iv_reg],
                environment,
            ),
        ],
        terminator: SelectedTerminator::Jump {
            instruction: inst(
                9,
                SelectedInstructionKind::Jump,
                keys.jump,
                &[],
                environment,
            ),
            successor: edge(1),
        },
    };

    let exit = SelectedBlock {
        id: SelectedBlockId(3),
        origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Return {
            instruction: inst(
                10,
                SelectedInstructionKind::ReturnUnit,
                keys.return_unit,
                &[],
                environment,
            ),
            psi_return_edge: EdgeId::new(2).unwrap(),
        },
    };

    SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            structural: Some(disjoint_contract()),
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(vec![preheader, header, body, exit]),
    }
}

pub(super) fn extend_header_bound(
    function: &mut SelectedFunction,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) {
    let mut compare = function.blocks[1].instructions.pop().unwrap();
    let original = compare.operands[1].virtual_register;
    let result = VirtualRegisterId(u32::try_from(function.virtual_registers.len()).unwrap());
    let instruction = function.blocks.maximum_instruction_id().unwrap().0 + 1;
    function.virtual_registers.push(VirtualRegister {
        id: result,
        class: compare.operands[1].class,
        scalar_type: u64_type(),
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(instruction),
            operand: 1,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    compare.operands[1].virtual_register = result;
    function.blocks[1].instructions = vec![
        inst(
            instruction,
            SelectedInstructionKind::ZeroExtendU32,
            environment.selected_keys().copy_i64,
            &[original, result],
            environment,
        ),
        compare,
    ];
}

fn vector_loop_with_extended_bound(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> SelectedFunction {
    let mut function = build_vector_loop_function(
        environment,
        None,
        4,
        4,
        SelectedInstructionKind::PackedAddF32x4Reg,
        environment.selected_keys().packed_add_f32x4_reg.unwrap(),
    );
    extend_header_bound(&mut function, environment);
    function
}

#[test]
fn vector_loop_computes_the_extended_bound_before_entering_the_wide_guard() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let mut function = vector_loop_with_extended_bound(&environment);
    let report = optimize_function_loops(
        &mut function,
        Some(&disjoint_contract()),
        &environment,
        LoopFeatureAvailability::GuaranteedAvx2,
    );
    assert_eq!(report.widened_loops, 1);
    let setup = function.blocks[0].instructions.last().unwrap();
    assert_eq!(setup.kind, SelectedInstructionKind::ZeroExtendU32);
    let bound = setup.operands[1].virtual_register;
    assert_eq!(function.blocks[1].instructions.len(), 1);
    assert_eq!(
        function.blocks[1].instructions[0].operands[1].virtual_register,
        bound
    );
    let SelectedTerminator::Jump { successor, .. } = &function.blocks[0].terminator else {
        panic!("expected preheader jump");
    };
    assert_ne!(successor.block, function.blocks[1].id);
    let guard = &function.blocks[function.block_index(successor.block).unwrap()];
    assert_eq!(guard.instructions[0].operands[1].virtual_register, bound);
    verify_selected_function_invariants_with_scratch(
        &function,
        &mut SelectedInvariantScratch::default(),
    )
    .unwrap();
}

fn append_index_copy(
    function: &mut SelectedFunction,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) {
    let index = function.blocks[1].instructions[1].operands[0].virtual_register;
    let mut temporary = function.virtual_registers.last().unwrap().clone();
    temporary.id = VirtualRegisterId(u32::try_from(function.virtual_registers.len()).unwrap());
    temporary.origin = VirtualRegisterOrigin::InstructionScratch {
        instruction: SelectedInstructionId(12),
        operand: 1,
    };
    function.blocks[1].instructions.push(inst(
        12,
        SelectedInstructionKind::CopyI64,
        environment.selected_keys().copy_i64,
        &[index, temporary.id],
        environment,
    ));
    function.virtual_registers.push(temporary);
}

#[test]
fn flag_preserving_index_copy_stays_in_the_cleanup_header() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let mut function = vector_loop_with_extended_bound(&environment);
    append_index_copy(&mut function, &environment);
    let report = optimize_function_loops(
        &mut function,
        Some(&disjoint_contract()),
        &environment,
        LoopFeatureAvailability::GuaranteedAvx2,
    );
    assert_eq!(report.widened_loops, 1);
    let header = &function.blocks[1].instructions;
    assert_eq!(header[0].kind, SelectedInstructionKind::CompareI64);
    assert_eq!(header[1].kind, SelectedInstructionKind::CopyI64);
    assert_eq!(
        header[0].operands[0].virtual_register,
        header[1].operands[0].virtual_register
    );
}

#[test]
fn counted_header_rejects_effects_carried_bounds_and_a_flag_clobber_after_compare() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let base = vector_loop_with_extended_bound(&environment);
    let index = base.blocks[1].instructions[1].operands[0].virtual_register;
    let bound = base.blocks[1].instructions[1].operands[1].virtual_register;
    let mut store = base.clone();
    store.blocks[1].instructions.push(inst(
        12,
        SelectedInstructionKind::StoreIndexed {
            byte_offset: 0,
            byte_size: 8,
            scale: 8,
        },
        keys.store_indexed.unwrap(),
        &[VirtualRegisterId(0), index, VirtualRegisterId(3)],
        &environment,
    ));
    store.blocks[1].instructions.rotate_right(1);

    let mut recurrence = base.clone();
    recurrence.blocks[1].instructions[0] = inst(
        11,
        SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
        keys.add_i64_immediate,
        &[bound, bound],
        &environment,
    );
    let mut varying = base.clone();
    varying.blocks[1].instructions[0].operands[0].virtual_register = index;
    let mut clobber = base;
    append_index_copy(&mut clobber, &environment);
    let destination = clobber.blocks[1].instructions[2].operands[1].virtual_register;
    clobber.blocks[1].instructions[2] = inst(
        12,
        SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
        keys.add_i64_immediate,
        &[index, destination],
        &environment,
    );

    for mut function in [store, recurrence, varying, clobber] {
        let before = function.clone();
        let report = optimize_function_loops(
            &mut function,
            Some(&disjoint_contract()),
            &environment,
            LoopFeatureAvailability::GuaranteedAvx2,
        );
        assert_eq!(report.widened_loops, 0);
        assert!(report.decisions.is_empty());
        assert_eq!(function, before);
    }
}

#[test]
fn portable_128b_contiguous_loop_widens_to_ymm_with_avx2_and_preserves_invariants() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let contract = disjoint_contract();
    let mut function = build_vector_loop_function(
        &environment,
        None,
        4,
        4,
        SelectedInstructionKind::PackedAddF32x4Reg,
        keys.packed_add_f32x4_reg.expect("packed_add_f32x4_reg"),
    );

    let report = optimize_function_loops(
        &mut function,
        Some(&contract),
        &environment,
        LoopFeatureAvailability::GuaranteedAvx2,
    );

    assert_eq!(report.widened_loops, 1);
    assert_eq!(report.decisions.len(), 1);
    let diagnostic = report.decisions[0].format_diagnostic();
    assert!(
        diagnostic.contains("selected         256 x 2")
            || diagnostic.contains("selected         256 x 1"),
        "expected widened 256-bit selection, got:\n{diagnostic}"
    );

    // Verify YMM load, add, and store were emitted alongside the original 128-bit cleanup tail.
    let has_load256 = function.blocks.iter().any(|block| {
        block.instructions.iter().any(|instruction| {
            matches!(
                instruction.kind,
                SelectedInstructionKind::PackedLoad256Indexed { scale: 4, .. }
            )
        })
    });
    let has_add256 = function.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|instruction| instruction.kind == SelectedInstructionKind::PackedAddF32x8Reg)
    });
    let has_store256 = function.blocks.iter().any(|block| {
        block.instructions.iter().any(|instruction| {
            matches!(
                instruction.kind,
                SelectedInstructionKind::PackedStore256Indexed { scale: 4, .. }
            )
        })
    });
    let has_tail_128 = function.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|instruction| instruction.kind == SelectedInstructionKind::PackedAddF32x4Reg)
    });
    assert!(has_load256 && has_add256 && has_store256 && has_tail_128);

    // Verify selected-plan invariants hold on the rewritten CFG.
    let mut scratch = SelectedInvariantScratch::default();
    verify_selected_function_invariants_with_scratch(&function, &mut scratch)
        .expect("rewritten function must satisfy selected invariants");
}

#[test]
fn portable_128b_loop_stays_narrow_without_avx2() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let contract = disjoint_contract();
    let mut function = build_vector_loop_function(
        &environment,
        None,
        4,
        4,
        SelectedInstructionKind::PackedAddF32x4Reg,
        keys.packed_add_f32x4_reg.unwrap(),
    );
    let original = function.clone();

    let report = optimize_function_loops(
        &mut function,
        Some(&contract),
        &environment,
        LoopFeatureAvailability::UnavailableAvx2,
    );

    assert_eq!(report.widened_loops, 0);
    assert_eq!(function, original);
    assert!(
        report.decisions[0]
            .format_diagnostic()
            .contains("AVX2 unavailable")
    );
}

#[test]
fn odd_constant_bound_emits_exact_cutoff_and_keeps_tail_while_single_iteration_stays_narrow() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let contract = disjoint_contract();

    // Odd count: 3 logical 128-bit iterations (`limit = 12`, `step = 4`, `wide_step = 8`).
    // Wide guard must compare `iv < 5` (`12 - 8 + 1 = 5`): runs wide body at `iv = 0 -> 8`,
    // then exits to 128-bit tail at `iv = 8 -> 12`.
    let mut odd_fn = build_vector_loop_function(
        &environment,
        Some(12),
        4,
        4,
        SelectedInstructionKind::PackedAddU32x4Reg,
        keys.packed_add_u32x4_reg.unwrap(),
    );
    let odd_report = optimize_function_loops(
        &mut odd_fn,
        Some(&contract),
        &environment,
        LoopFeatureAvailability::GuaranteedAvx2,
    );
    assert_eq!(odd_report.widened_loops, 1);
    let has_exact_cutoff_5 = odd_fn.blocks.iter().any(|block| {
        block.instructions.iter().any(|instruction| {
            instruction.kind
                == SelectedInstructionKind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(5),
                }
        })
    });
    assert!(
        has_exact_cutoff_5,
        "expected exact odd-count cutoff `iv < 5`"
    );
    let mut scratch = SelectedInvariantScratch::default();
    verify_selected_function_invariants_with_scratch(&odd_fn, &mut scratch)
        .expect("odd-count widened loop must satisfy selected invariants");

    // Exact 1-iteration constant bound (`limit = 4`, `step = 4`): must stay narrow.
    let mut single_fn = build_vector_loop_function(
        &environment,
        Some(4),
        4,
        4,
        SelectedInstructionKind::PackedAddU32x4Reg,
        keys.packed_add_u32x4_reg.unwrap(),
    );
    let single_original = single_fn.clone();
    let single_report = optimize_function_loops(
        &mut single_fn,
        Some(&contract),
        &environment,
        LoopFeatureAvailability::GuaranteedAvx2,
    );
    assert_eq!(single_report.widened_loops, 0);
    assert_eq!(single_fn, single_original);
}

#[test]
fn non_contiguous_stride_and_unsupported_op_fail_closed() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let contract = disjoint_contract();

    // Non-contiguous stride: `scale = 4, step = 8` -> 32 bytes/iteration != 16 bytes.
    let mut strided_fn = build_vector_loop_function(
        &environment,
        None,
        4,
        8,
        SelectedInstructionKind::PackedAddF32x4Reg,
        keys.packed_add_f32x4_reg.unwrap(),
    );
    let strided_original = strided_fn.clone();
    let strided_report = optimize_function_loops(
        &mut strided_fn,
        Some(&contract),
        &environment,
        LoopFeatureAvailability::GuaranteedAvx2,
    );
    assert_eq!(strided_report.widened_loops, 0);
    assert_eq!(strided_fn, strided_original);

    // Unsupported (non-whitelisted) 128-bit op: `PackedDivF32x4Reg` has no whitelisted 256b entry.
    if let Some(div_key) = keys.packed_div_f32x4_reg {
        let mut unsupported_fn = build_vector_loop_function(
            &environment,
            None,
            4,
            4,
            SelectedInstructionKind::PackedDivF32x4Reg,
            div_key,
        );
        let unsupported_original = unsupported_fn.clone();
        let unsupported_report = optimize_function_loops(
            &mut unsupported_fn,
            Some(&contract),
            &environment,
            LoopFeatureAvailability::GuaranteedAvx2,
        );
        assert_eq!(unsupported_report.widened_loops, 0);
        assert_eq!(unsupported_fn, unsupported_original);
        assert!(
            unsupported_report.decisions[0]
                .format_diagnostic()
                .contains("non-lane-equivalent or unsupported operation")
        );
    }

    // Missing Stage-03 structural contract fails closed.
    let mut unproved_fn = build_vector_loop_function(
        &environment,
        None,
        4,
        4,
        SelectedInstructionKind::PackedAddF32x4Reg,
        keys.packed_add_f32x4_reg.unwrap(),
    );
    let unproved_original = unproved_fn.clone();
    let unproved_report = optimize_function_loops(
        &mut unproved_fn,
        None,
        &environment,
        LoopFeatureAvailability::GuaranteedAvx2,
    );
    assert_eq!(unproved_report.widened_loops, 0);
    assert_eq!(unproved_fn, unproved_original);

    // Overlapping stride (`scale = 4, step = 2` -> 8 bytes/iter < 16 bytes) fails closed.
    let mut overlap_fn = build_vector_loop_function(
        &environment,
        None,
        4,
        2,
        SelectedInstructionKind::PackedAddF32x4Reg,
        keys.packed_add_f32x4_reg.unwrap(),
    );
    let overlap_original = overlap_fn.clone();
    let overlap_report = optimize_function_loops(
        &mut overlap_fn,
        Some(&contract),
        &environment,
        LoopFeatureAvailability::GuaranteedAvx2,
    );
    assert_eq!(overlap_report.widened_loops, 0);
    assert_eq!(overlap_fn, overlap_original);
}

#[test]
fn strided_2d_compute_heavy_in_lanes_loop_emits_paired_ymm_and_passes_invariants() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let contract = disjoint_contract();
    let load128_key = keys.packed_load32_indexed.expect("packed_load32_indexed");
    let store128_key = keys.packed_store32_indexed.expect("packed_store32_indexed");
    let vec_bin_key = keys.packed_add_f32x4_reg.expect("vec128 binary key");
    let vec_un_key = keys.packed_copy_128_reg.expect("vec128 unary key");
    let mulhrs_key = keys
        .packed_mul_high_round_scale_i16x8_reg
        .expect("mulhrs i16x8 key");

    let gpr_class = environment.constraint(keys.add_i64).unwrap().operands[0].class;
    let vec128_class = environment.constraint(load128_key).unwrap().operands[2].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

    let destination_pointer = VirtualRegisterId(0);
    let source_a_pointer = VirtualRegisterId(1);
    let source_b_pointer = VirtualRegisterId(2);
    let limit_register = VirtualRegisterId(3);
    let iv_reg = VirtualRegisterId(4);
    let v_a = VirtualRegisterId(5);
    let v_b = VirtualRegisterId(6);
    let v_w_a = VirtualRegisterId(7);
    let v_w_b = VirtualRegisterId(8);
    let v_sum = VirtualRegisterId(9);
    let v_scaled = VirtualRegisterId(10);
    let v_clamped_lo = VirtualRegisterId(11);
    let v_clamped_hi = VirtualRegisterId(12);
    let v_packed = VirtualRegisterId(13);

    let make_vreg = |id: VirtualRegisterId, scalar_type, class, origin| VirtualRegister {
        id,
        scalar_type,
        class,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let virtual_registers = vec![
        make_vreg(
            destination_pointer,
            u64_ty,
            gpr_class,
            VirtualRegisterOrigin::StructuralParameter {
                place: PlaceId::new(1).unwrap(),
                parameter_index: 0,
            },
        ),
        make_vreg(
            source_a_pointer,
            u64_ty,
            gpr_class,
            VirtualRegisterOrigin::StructuralParameter {
                place: PlaceId::new(2).unwrap(),
                parameter_index: 1,
            },
        ),
        make_vreg(
            source_b_pointer,
            u64_ty,
            gpr_class,
            VirtualRegisterOrigin::StructuralParameter {
                place: PlaceId::new(3).unwrap(),
                parameter_index: 2,
            },
        ),
        make_vreg(
            limit_register,
            u64_ty,
            gpr_class,
            VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 3,
            },
        ),
        make_vreg(
            iv_reg,
            u64_ty,
            gpr_class,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
        ),
        make_vreg(
            v_a,
            u128_ty,
            vec128_class,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(4),
                operand: 2,
            },
        ),
        make_vreg(
            v_b,
            u128_ty,
            vec128_class,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(5),
                operand: 2,
            },
        ),
        make_vreg(
            v_w_a,
            u128_ty,
            vec128_class,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(6),
                operand: 1,
            },
        ),
        make_vreg(
            v_w_b,
            u128_ty,
            vec128_class,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(7),
                operand: 1,
            },
        ),
        make_vreg(
            v_sum,
            u128_ty,
            vec128_class,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(8),
                operand: 2,
            },
        ),
        make_vreg(
            v_scaled,
            u128_ty,
            vec128_class,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(9),
                operand: 2,
            },
        ),
        make_vreg(
            v_clamped_lo,
            u128_ty,
            vec128_class,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(10),
                operand: 2,
            },
        ),
        make_vreg(
            v_clamped_hi,
            u128_ty,
            vec128_class,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(11),
                operand: 2,
            },
        ),
        make_vreg(
            v_packed,
            u128_ty,
            vec128_class,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(12),
                operand: 2,
            },
        ),
    ];

    let edge = |target: u32| SelectedSuccessor {
        block: SelectedBlockId(target),
        source_target: BlockId::new(u64::from(target) + 1).unwrap(),
        psi_edge: Some(EdgeId::new(1).unwrap()),
        role: SelectedSuccessorRole::Semantic,
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    // 2D strided row loop: `scale = 1, step = 64` (64-byte row stride > 16B).
    let preheader = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(0),
            },
            keys.materialize_i64,
            &[iv_reg],
            &environment,
        )],
        terminator: SelectedTerminator::Jump {
            instruction: inst(
                1,
                SelectedInstructionKind::Jump,
                keys.jump,
                &[],
                &environment,
            ),
            successor: edge(1),
        },
    };
    let header = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: vec![inst(
            2,
            SelectedInstructionKind::CompareI64,
            keys.compare_i64,
            &[iv_reg, limit_register],
            &environment,
        )],
        terminator: SelectedTerminator::ConditionalBranchU64LessThan {
            instruction: inst(
                3,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                &environment,
            ),
            when_less: edge(2),
            when_not_less: edge(3),
        },
    };
    let body = SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: vec![
            inst(
                4,
                SelectedInstructionKind::PackedLoad128Indexed {
                    byte_offset: 0,
                    scale: 1,
                },
                load128_key,
                &[source_a_pointer, iv_reg, v_a],
                &environment,
            ),
            inst(
                5,
                SelectedInstructionKind::PackedLoad128Indexed {
                    byte_offset: 0,
                    scale: 1,
                },
                load128_key,
                &[source_b_pointer, iv_reg, v_b],
                &environment,
            ),
            inst(
                6,
                SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                vec_un_key,
                &[v_a, v_w_a],
                &environment,
            ),
            inst(
                7,
                SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg,
                vec_un_key,
                &[v_b, v_w_b],
                &environment,
            ),
            inst(
                8,
                SelectedInstructionKind::PackedAddI16x8Reg,
                vec_bin_key,
                &[v_w_a, v_w_b, v_sum],
                &environment,
            ),
            inst(
                9,
                SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg,
                mulhrs_key,
                &[v_sum, v_w_a, v_scaled],
                &environment,
            ),
            inst(
                10,
                SelectedInstructionKind::PackedMinI16x8Reg,
                vec_bin_key,
                &[v_scaled, v_w_b, v_clamped_lo],
                &environment,
            ),
            inst(
                11,
                SelectedInstructionKind::PackedMaxI16x8Reg,
                vec_bin_key,
                &[v_clamped_lo, v_w_a, v_clamped_hi],
                &environment,
            ),
            inst(
                12,
                SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg,
                vec_bin_key,
                &[v_clamped_hi, v_sum, v_packed],
                &environment,
            ),
            inst(
                13,
                SelectedInstructionKind::PackedStore128Indexed {
                    byte_offset: 0,
                    scale: 1,
                },
                store128_key,
                &[destination_pointer, iv_reg, v_packed],
                &environment,
            ),
            inst(
                14,
                SelectedInstructionKind::WrappingAddI64Immediate { offset: 64 },
                keys.add_i64_immediate,
                &[iv_reg, iv_reg],
                &environment,
            ),
        ],
        terminator: SelectedTerminator::Jump {
            instruction: inst(
                15,
                SelectedInstructionKind::Jump,
                keys.jump,
                &[],
                &environment,
            ),
            successor: edge(1),
        },
    };
    let exit = SelectedBlock {
        id: SelectedBlockId(3),
        origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Return {
            instruction: inst(
                16,
                SelectedInstructionKind::ReturnUnit,
                keys.return_unit,
                &[],
                &environment,
            ),
            psi_return_edge: EdgeId::new(2).unwrap(),
        },
    };

    let mut function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            structural: Some(contract.clone()),
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(vec![preheader, header, body, exit]),
    };

    let report = optimize_function_loops(
        &mut function,
        Some(&contract),
        &environment,
        LoopFeatureAvailability::GuaranteedAvx2,
    );
    assert_eq!(report.widened_loops, 1);

    // Verify paired-row pack/unpack and InLanes 256-bit AVX2 ops were emitted.
    assert!(
        function
            .instructions()
            .any(|row| row.kind == SelectedInstructionKind::PackedInsertHigh128Of256Reg)
    );
    assert!(
        function
            .instructions()
            .any(|row| row.kind == SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg)
    );
    assert!(
        function
            .instructions()
            .any(|row| row.kind == SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg)
    );
    assert!(
        function
            .instructions()
            .any(|row| row.kind == SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg)
    );
    assert!(function.instructions().any(|row| {
        row.kind == SelectedInstructionKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
    }));
    assert!(
        function
            .instructions()
            .any(|row| row.kind == SelectedInstructionKind::PackedExtractLow128Of256Reg)
    );
    assert!(
        function
            .instructions()
            .any(|row| row.kind == SelectedInstructionKind::PackedExtractHigh128Of256Reg)
    );

    let mut scratch = SelectedInvariantScratch::default();
    verify_selected_function_invariants_with_scratch(&function, &mut scratch)
        .expect("widened 2D strided-row function must satisfy all selected-function invariants");
}

#[test]
fn runtime_cpu_supports_avx2_guard_enables_widening_and_disabled_policy_refuses() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let contract = disjoint_contract();
    let probe_key = keys.cpu_feature_probe.expect("cpu_feature_probe key");
    let gpr_class = environment.constraint(keys.add_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mut base_function = build_vector_loop_function(
        &environment,
        None,
        4,
        4,
        SelectedInstructionKind::PackedAddF32x4Reg,
        keys.packed_add_f32x4_reg.unwrap(),
    );

    // Prepend a runtime `CpuFeatureProbe(Avx2)` guard block (SelectedBlockId(4)) that
    // branches to the loop preheader (SelectedBlockId(0)) when AVX2 is present and to
    // the exit block (SelectedBlockId(3)) otherwise.
    let probe_register = VirtualRegisterId(base_function.virtual_registers.len() as u32);
    let next_id = base_function
        .instructions_and_terminators()
        .map(|row| row.id.0)
        .max()
        .unwrap_or(0)
        + 1;
    Arc::make_mut(&mut base_function.contracts)
        .virtual_registers
        .push(VirtualRegister {
            id: probe_register,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(next_id),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    let edge = |target: u32| SelectedSuccessor {
        block: SelectedBlockId(target),
        source_target: BlockId::new(u64::from(target) + 1).unwrap(),
        psi_edge: Some(EdgeId::new(1).unwrap()),
        role: SelectedSuccessorRole::Semantic,
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };
    let guard_block = SelectedBlock {
        id: SelectedBlockId(4),
        origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
        instructions: vec![
            inst(
                next_id,
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::CpuFeatureProbe(
                        target::CpuFeature::X86_64(target::X86TargetFeature::Avx2),
                    ),
                },
                probe_key,
                &[probe_register],
                &environment,
            ),
            inst(
                next_id + 1,
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                &[probe_register],
                &environment,
            ),
        ],
        terminator: SelectedTerminator::ConditionalBranch {
            instruction: inst(
                next_id + 2,
                SelectedInstructionKind::ConditionalBranchNonZero,
                keys.conditional_branch,
                &[],
                &environment,
            ),
            when_nonzero: edge(0),
            when_zero: edge(3),
        },
    };
    base_function.blocks.push(guard_block);
    base_function.entry_block = SelectedBlockId(4);

    // 1. Baseline x86-64 policies (Avx2 = Runtime): dominating probe enables widening!
    let runtime_policies = target::target_cpu_feature_policies(
        target::TargetProfile::LinuxX64,
        target::X86FeatureSet::EMPTY,
        &[],
    )
    .unwrap()
    .unwrap();
    let mut guarded_fn = base_function.clone();
    let runtime_report = optimize_function_loops_with_policies(
        &mut guarded_fn,
        Some(&contract),
        &environment,
        runtime_policies,
    );
    assert_eq!(runtime_report.widened_loops, 1);
    assert!(
        guarded_fn
            .instructions()
            .any(|row| row.kind == SelectedInstructionKind::PackedAddF32x8Reg)
    );
    let mut scratch = SelectedInvariantScratch::default();
    verify_selected_function_invariants_with_scratch(&guarded_fn, &mut scratch)
        .expect("runtime-guarded widened function must satisfy selected-function invariants");

    // 1b. With automatic runtime versioning enabled, the dominating probe must be
    //     reused with zero duplicate probes emitted.
    let mut guarded_versioned_fn = base_function.clone();
    let guarded_versioned_report = optimize_function_loops_with_versioning(
        &mut guarded_versioned_fn,
        Some(&contract),
        &environment,
        runtime_policies,
        calling_conventions::CallingPolicy::native_for_target(environment.target()),
        true,
    );
    assert_eq!(guarded_versioned_report.widened_loops, 1);
    let probe_count = guarded_versioned_fn
        .instructions()
        .filter(|row| {
            matches!(
                row.kind,
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_)
                }
            )
        })
        .count();
    assert_eq!(
        probe_count, 1,
        "dominating CpuFeatureProbe(Avx2) must be reused with zero extra probes"
    );
    verify_selected_function_invariants_with_scratch(&guarded_versioned_fn, &mut scratch)
        .expect("dominating-guard widened function must satisfy selected-function invariants");

    // 2. Disabled Avx2 policy: must refuse fail-closed even inside the probed branch!
    let disabled_policies = target::target_cpu_feature_policies(
        target::TargetProfile::LinuxX64,
        target::X86FeatureSet::EMPTY,
        &[(
            target::CpuFeature::X86_64(target::X86TargetFeature::Avx2),
            target::CpuFeaturePolicy::Disabled,
        )],
    )
    .unwrap()
    .unwrap();
    let mut disabled_fn = base_function.clone();
    let disabled_report = optimize_function_loops_with_policies(
        &mut disabled_fn,
        Some(&contract),
        &environment,
        disabled_policies,
    );
    assert_eq!(disabled_report.widened_loops, 0);
    assert_eq!(disabled_fn, base_function);
}

#[test]
fn runtime_loop_versioning_emits_probe_and_fallback_and_refuses_short_or_disabled_loops() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let contract = disjoint_contract();
    let avx2 = target::CpuFeature::X86_64(target::X86TargetFeature::Avx2);
    let runtime_policies = target::target_cpu_feature_policies(
        target::TargetProfile::LinuxX64,
        target::X86FeatureSet::EMPTY,
        &[],
    )
    .unwrap()
    .unwrap();

    let count_probes = |function: &SelectedFunction| {
        function
            .instructions()
            .filter(|row| {
                matches!(
                    row.kind,
                    SelectedInstructionKind::RegisterAccess {
                        operation: selected_instructions::RegisterOperation::CpuFeatureProbe(
                            feature
                        )
                    } if feature == avx2
                )
            })
            .count()
    };

    // 1. Unguarded runtime-bound profitable loop under Runtime AVX2 policy:
    //    emits CpuFeatureProbe(Avx2) + break-even guard + widened AVX2 body + shared baseline fallback.
    let mut versioned_fn = build_vector_loop_function(
        &environment,
        None,
        4,
        4,
        SelectedInstructionKind::PackedAddF32x4Reg,
        keys.packed_add_f32x4_reg.unwrap(),
    );
    let versioned_report = optimize_function_loops_with_versioning(
        &mut versioned_fn,
        Some(&contract),
        &environment,
        runtime_policies,
        calling_conventions::CallingPolicy::native_for_target(environment.target()),
        true,
    );
    assert_eq!(versioned_report.widened_loops, 1);
    assert_eq!(count_probes(&versioned_fn), 1);
    assert!(
        versioned_fn
            .instructions()
            .any(|row| row.kind == SelectedInstructionKind::PackedAddF32x8Reg)
    );
    // Original 128-bit loop remains intact as non-AVX2 fallback & cleanup tail.
    assert!(
        versioned_fn
            .instructions()
            .any(|row| row.kind == SelectedInstructionKind::PackedAddF32x4Reg)
    );
    let mut scratch = SelectedInvariantScratch::default();
    verify_selected_function_invariants_with_scratch(&versioned_fn, &mut scratch)
        .expect("runtime-versioned function must satisfy all selected-function invariants");

    // 2. Short constant-bound loop below break-even (8 floats = 2 iters = 1 wide group < minimum_groups):
    //    stays unversioned with 0 probes emitted!
    let mut short_fn = build_vector_loop_function(
        &environment,
        Some(8),
        4,
        4,
        SelectedInstructionKind::PackedAddF32x4Reg,
        keys.packed_add_f32x4_reg.unwrap(),
    );
    let short_original = short_fn.clone();
    let short_report = optimize_function_loops_with_versioning(
        &mut short_fn,
        Some(&contract),
        &environment,
        runtime_policies,
        calling_conventions::CallingPolicy::native_for_target(environment.target()),
        true,
    );
    assert_eq!(short_report.widened_loops, 0);
    assert_eq!(count_probes(&short_fn), 0);
    assert_eq!(short_fn, short_original);

    // 3. Disabled AVX2 policy: stays unversioned even for runtime-bound loops!
    let disabled_policies = target::target_cpu_feature_policies(
        target::TargetProfile::LinuxX64,
        target::X86FeatureSet::EMPTY,
        &[(avx2, target::CpuFeaturePolicy::Disabled)],
    )
    .unwrap()
    .unwrap();
    let mut disabled_fn = build_vector_loop_function(
        &environment,
        None,
        4,
        4,
        SelectedInstructionKind::PackedAddF32x4Reg,
        keys.packed_add_f32x4_reg.unwrap(),
    );
    let disabled_original = disabled_fn.clone();
    let disabled_report = optimize_function_loops_with_versioning(
        &mut disabled_fn,
        Some(&contract),
        &environment,
        disabled_policies,
        calling_conventions::CallingPolicy::native_for_target(environment.target()),
        true,
    );
    assert_eq!(disabled_report.widened_loops, 0);
    assert_eq!(count_probes(&disabled_fn), 0);
    assert_eq!(disabled_fn, disabled_original);

    // 4. Guaranteed AVX2 policy: widens directly with 0 probes emitted!
    let guaranteed_policies = target::target_cpu_feature_policies(
        target::TargetProfile::LinuxX64,
        target::X86FeatureSet::EMPTY,
        &[(avx2, target::CpuFeaturePolicy::Guaranteed)],
    )
    .unwrap()
    .unwrap();
    let mut guaranteed_fn = build_vector_loop_function(
        &environment,
        None,
        4,
        4,
        SelectedInstructionKind::PackedAddF32x4Reg,
        keys.packed_add_f32x4_reg.unwrap(),
    );
    let guaranteed_report = optimize_function_loops_with_versioning(
        &mut guaranteed_fn,
        Some(&contract),
        &environment,
        guaranteed_policies,
        calling_conventions::CallingPolicy::native_for_target(environment.target()),
        true,
    );
    assert_eq!(guaranteed_report.widened_loops, 1);
    assert_eq!(count_probes(&guaranteed_fn), 0);
}

#[test]
fn zmm_integer_group_requires_foundation_and_byte_word_and_keeps_tail() {
    use selected_instructions::SelectedInstructionKind as Kind;
    use target::{TargetCpuFeaturePolicies, X86FeatureSet, X86TargetFeature};
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let avx2 = X86FeatureSet::from_feature(X86TargetFeature::Avx2);
    let foundation = avx2.with(X86TargetFeature::Avx512f);
    let both = foundation.with(X86TargetFeature::Avx512bw);
    for (features, limit, expected) in [
        (avx2, Some(36), false),
        (foundation, Some(36), false),
        (both, Some(12), false),
        (both, Some(36), true),
        (both, None, true),
    ] {
        let mut function = build_vector_loop_function(
            &environment,
            limit,
            4,
            4,
            Kind::PackedAddU8x16Reg,
            keys.packed_add_f32x4_reg.unwrap(),
        );
        let report = optimize_function_loops_with_policies(
            &mut function,
            Some(&disjoint_contract()),
            &environment,
            TargetCpuFeaturePolicies::X86_64 {
                guaranteed: features.with_implied(),
                disabled: X86FeatureSet::EMPTY,
            },
        );
        let diagnostic = report.decisions[0].format_diagnostic();
        assert_eq!(
            diagnostic.contains("selected         512 x 1"),
            expected,
            "{diagnostic}"
        );
        let kinds: Vec<_> = function
            .blocks
            .iter()
            .flat_map(|block| {
                block
                    .instructions
                    .iter()
                    .map(|instruction| instruction.kind)
            })
            .collect();
        assert_eq!(
            kinds.contains(&Kind::PackedLoad512 { byte_offset: 0 }),
            expected
        );
        assert_eq!(
            kinds.contains(&Kind::PackedStore512 { byte_offset: 0 }),
            expected
        );
        assert!(kinds.contains(&Kind::PackedAddU8x16Reg));
        if expected {
            assert!(kinds.contains(&Kind::PackedIntegerBinary512 {
                operation: selected_instructions::instructions::IntegerBinary512::AddByte
            }));
            assert_eq!(
                kinds
                    .iter()
                    .filter(|&&kind| kind == Kind::AddShiftedLeftI64 { shift: 2 })
                    .count(),
                3
            );
            assert!(kinds.contains(&Kind::WrappingAddI64Immediate { offset: 16 }));
        }
        verify_selected_function_invariants_with_scratch(
            &function,
            &mut SelectedInvariantScratch::default(),
        )
        .unwrap();
    }
}

#[test]
fn zmm_address_keeps_scale_and_byte_offset_separate() {
    use selected_instructions::SelectedInstructionKind as Kind;
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    for scale in [0, 1, 2, 3, 4, 8, 16] {
        for (indexed, direct) in [
            (
                Kind::PackedLoad256Indexed {
                    byte_offset: 65,
                    scale,
                },
                Kind::PackedLoad512 { byte_offset: 65 },
            ),
            (
                Kind::PackedStore256Indexed {
                    byte_offset: 65,
                    scale,
                },
                Kind::PackedStore512 { byte_offset: 65 },
            ),
        ] {
            let result = super::widening::widen_lane_equivalent_256_to_512(indexed, &keys);
            if matches!(scale, 1 | 2 | 4 | 8) {
                let (kind, _, address) = result.unwrap();
                assert_eq!(kind, direct);
                assert_eq!(
                    address,
                    Some(if scale == 1 {
                        Kind::WrappingAddI64
                    } else {
                        Kind::AddShiftedLeftI64 {
                            shift: scale.trailing_zeros() as u8,
                        }
                    })
                );
            } else {
                assert!(result.is_none());
            }
        }
    }
}

#[test]
fn explicit_ymm_pairs_require_zmm_features_and_lane_equivalence() {
    use selected_instructions::{
        SelectedInstructionKind as Kind, instructions::IntegerBinary512 as Binary,
    };
    use target::{TargetCpuFeaturePolicies, X86FeatureSet, X86TargetFeature};
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let avx2 = X86FeatureSet::from_feature(X86TargetFeature::Avx2);
    let foundation = avx2.with(X86TargetFeature::Avx512f);
    let both = foundation.with(X86TargetFeature::Avx512bw);
    let both_with_dq = both.with(X86TargetFeature::Avx512dq);
    for (features, limit, step, operation, expected) in [
        (
            both,
            Some(40),
            8,
            Kind::PackedAddU8x32Reg,
            Some(Binary::AddByte),
        ),
        (
            both,
            Some(40),
            8,
            Kind::PackedSaturatingSubI16x16Reg,
            Some(Binary::SubSignedWordSaturating),
        ),
        (
            both,
            None,
            8,
            Kind::PackedAddI16x16Reg,
            Some(Binary::AddWord),
        ),
        (avx2, Some(40), 8, Kind::PackedAddU8x32Reg, None),
        (foundation, Some(40), 8, Kind::PackedAddU8x32Reg, None),
        (both, Some(8), 8, Kind::PackedAddU8x32Reg, None),
        (both, Some(40), 4, Kind::PackedAddU8x32Reg, None),
        (both, Some(48), 12, Kind::PackedAddU8x32Reg, None),
        // 8- and 16-bit vector compares widen with AVX512BW and fail closed without it.
        (
            both,
            Some(40),
            8,
            Kind::PackedEqualU8x32Reg,
            Some(Binary::CmpEqByte),
        ),
        (foundation, Some(40), 8, Kind::PackedEqualU8x32Reg, None),
        (
            both,
            Some(40),
            8,
            Kind::PackedCmpGtI8x32Reg,
            Some(Binary::CmpGtSignedByte),
        ),
        (
            both,
            Some(40),
            8,
            Kind::PackedCmpEqI16x16Reg,
            Some(Binary::CmpEqWord),
        ),
        (
            both,
            Some(40),
            8,
            Kind::PackedCmpGtI16x16Reg,
            Some(Binary::CmpGtSignedWord),
        ),
        // 64-bit vector compares widen with AVX512DQ (`vpmovm2q`) and fail closed without it.
        (
            both_with_dq,
            Some(40),
            8,
            Kind::PackedCmpEqI64x4Reg,
            Some(Binary::CmpEqQword),
        ),
        (both, Some(40), 8, Kind::PackedCmpEqI64x4Reg, None),
        (
            both_with_dq,
            Some(40),
            8,
            Kind::PackedCmpGtI64x4Reg,
            Some(Binary::CmpGtSignedQword),
        ),
        (both, Some(40), 8, Kind::PackedCmpGtI64x4Reg, None),
        (both, Some(40), 8, Kind::PackedShuffleBytesU8x32Reg, None),
    ] {
        let mut function = build_vector_loop_function(
            &environment,
            limit,
            4,
            step,
            operation,
            keys.packed_add_f32x8_reg.unwrap(),
        );
        let original_blocks = function.blocks.len();
        let report = optimize_function_loops_with_policies(
            &mut function,
            Some(&disjoint_contract()),
            &environment,
            TargetCpuFeaturePolicies::X86_64 {
                guaranteed: features.with_implied(),
                disabled: X86FeatureSet::EMPTY,
            },
        );
        assert_eq!(
            report.widened_loops,
            usize::from(expected.is_some()),
            "{operation:?} {limit:?} {step} {:?}",
            report.decisions
        );
        let kinds: Vec<_> = function
            .blocks
            .iter()
            .flat_map(|block| {
                block
                    .instructions
                    .iter()
                    .map(|instruction| instruction.kind)
            })
            .collect();
        assert!(kinds.contains(&operation));
        assert!(kinds.contains(&Kind::WrappingAddI64Immediate {
            offset: i32::try_from(step).unwrap()
        }));
        if let Some(operation) = expected {
            assert!(kinds.contains(&Kind::PackedIntegerBinary512 { operation }));
            assert!(kinds.contains(&Kind::PackedLoad512 { byte_offset: 0 }));
            assert!(kinds.contains(&Kind::PackedStore512 { byte_offset: 0 }));
            assert!(kinds.contains(&Kind::WrappingAddI64Immediate { offset: 16 }));
            if limit.is_some() {
                // Starts 0 and 16 pass the strict cutoff. IV 32 runs once in the YMM tail.
                assert!(kinds.contains(&Kind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(25)
                }));
            }
        } else {
            assert_eq!(function.blocks.len(), original_blocks);
            assert!(!kinds.iter().any(|kind| {
                kind.vector_metadata()
                    .is_some_and(|metadata| metadata.requires_avx512)
            }));
        }
        use crate::simd_lowering_verifier::{SimdLoweringRequest, SimdProof, verify_simd_lowering};
        verify_simd_lowering(
            &function,
            environment.target(),
            SimdLoweringRequest {
                machine: function.machine,
                required_bits: if expected.is_some() { 512 } else { 256 },
                proof: SimdProof::X86(features),
            },
        )
        .unwrap();
        verify_selected_function_invariants_with_scratch(
            &function,
            &mut SelectedInvariantScratch::default(),
        )
        .unwrap();
    }
}

#[test]
fn explicit_ymm_fma_preserves_the_zero_accumulator() {
    use selected_instructions::SelectedInstructionKind as Kind;
    use target::{TargetCpuFeaturePolicies, X86FeatureSet, X86TargetFeature};
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let mut function = build_vector_loop_function(
        &environment,
        Some(40),
        4,
        8,
        Kind::PackedAddF32x8Reg,
        keys.packed_add_f32x8_reg.unwrap(),
    );
    function.blocks[2].instructions[1] = inst(
        5,
        Kind::PackedMaterializeZero256,
        keys.packed_materialize_zero_256.unwrap(),
        &[VirtualRegisterId(6)],
        &environment,
    );
    function.virtual_registers[6].origin = VirtualRegisterOrigin::InstructionScratch {
        instruction: SelectedInstructionId(5),
        operand: 0,
    };
    function.blocks[2].instructions[2] = inst(
        6,
        Kind::PackedFmaF32x8Reg,
        keys.packed_fma_f32x8_reg.unwrap(),
        &[
            VirtualRegisterId(6),
            VirtualRegisterId(5),
            VirtualRegisterId(5),
            VirtualRegisterId(7),
        ],
        &environment,
    );
    function.virtual_registers[7].origin = VirtualRegisterOrigin::InstructionScratch {
        instruction: SelectedInstructionId(6),
        operand: 3,
    };
    let report = optimize_function_loops_with_policies(
        &mut function,
        Some(&disjoint_contract()),
        &environment,
        TargetCpuFeaturePolicies::X86_64 {
            guaranteed: X86FeatureSet::from_feature(X86TargetFeature::Avx2)
                .with(X86TargetFeature::Fma3)
                .with(X86TargetFeature::Avx512f)
                .with(X86TargetFeature::Avx512bw)
                .with_implied(),
            disabled: X86FeatureSet::EMPTY,
        },
    );
    assert_eq!(report.widened_loops, 1);
    let instructions = || {
        function
            .blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
    };
    let zero = instructions()
        .find(|row| row.kind == Kind::PackedMaterializeZero512)
        .unwrap();
    let fma = instructions()
        .find(|row| row.kind == Kind::PackedFmaF32x16)
        .unwrap();
    assert_eq!(
        fma.operands[2].virtual_register,
        zero.operands[0].virtual_register
    );
    assert_eq!(fma.operands[3].tied_to, Some(2));
    assert_ne!(
        fma.operands[0].virtual_register,
        fma.operands[2].virtual_register
    );
    verify_selected_function_invariants_with_scratch(
        &function,
        &mut SelectedInvariantScratch::default(),
    )
    .unwrap();
}
