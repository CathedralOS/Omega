// Tests for DCE, copy propagation, GPR-pair round-trip elimination, dead local
// store and zero-init elision, baseline addressing deferral, foreign-call
// scalar home preservation, and atomic/fence barriers.

use super::super::fixtures::*;
use super::*;
use selected_instructions::{
    SelectedInstructionKind as Kind, SelectedInstructionProvenanceData, SelectedSuccessor,
};
use semantic_vocabulary::OperationId;

fn run_empty_dce(function: &mut SelectedFunction) {
    super::cleanup::dce_and_copy_prop(
        function,
        &super::SlotMap::new(),
        &super::FlatSet::new(),
        &super::FlatMap::new(),
        |_| false,
        |_| false,
    );
}

fn run_dce_without_store_forwarding(function: &mut SelectedFunction) {
    let multi_def =
        crate::selected_rewrites::vector_promotion::slot_analysis::collect_multi_def_vregs(
            function,
        );
    crate::selected_rewrites::vector_promotion::cleanup::DceScratch::default().run(
        function,
        crate::selected_rewrites::vector_promotion::cleanup::DceInputs {
            slot_sizes: &super::SlotMap::new(),
            non_escaping_slots: &super::FlatSet::new(),
            structural_edge_read_slots: &super::FlatMap::new(),
            allow_store_forwarding: false,
            run_dse: true,
        },
        &|register| multi_def.contains(&register),
        &|_| false,
    );
}

fn build_normalized_foreign_call(
    instruction: u32,
    foreign_operation: OperationId,
    boundary_entry_plan: calling_conventions::BoundaryEntryPlan,
    locator: target::NormalizedForeignLocator,
    requirement_identity: &str,
    scalar_arguments: Vec<target_vocabulary::TargetUnitScalarCallArgument>,
    result: target_vocabulary::TargetBoundaryResult,
) -> selected_instructions::SelectedNormalizedForeignCall {
    selected_instructions::SelectedNormalizedForeignCall {
        transport: Default::default(),
        instruction: SelectedInstructionId(instruction),
        invocation_site: semantic_vocabulary::InvocationSite::Operation(foreign_operation),
        call: target_vocabulary::LegalizedNormalizedForeignCall {
            suspension_crossing: None,
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            provider_execution: target_vocabulary::ProviderExecutionBinding::from_execution_record(
                target_vocabulary::ProviderPlanReportIdentity::new(1).unwrap(),
                1,
                2,
                3,
                4,
            )
            .unwrap()
            .into(),
            binding: target_vocabulary::NormalizedForeignCallBinding {
                boundary_entry_plan,
                mechanism: target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                    stack: target_vocabulary::NativeBindingStack::Hosted,
                    locator,
                    receipt: [0u8; 32],
                    requirement_identity: requirement_identity.into(),
                },
            },
            scalar_arguments: scalar_arguments.into(),
            structural_arguments: Arc::from([]),
            structural_indices: Arc::from([]),
            descriptor_input: None,
            result,
            callbacks: Arc::from([]),
        },
        effect: operation_evidence::provenance::EffectLink {
            input: 1,
            output: 2,
        },
        ownership: Vec::new(),
    }
}

fn provenance_with_operation_and_value(
    operation: OperationId,
    source_value: u64,
) -> SelectedInstructionProvenance {
    SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
        operations: vec![operation],
        values: vec![ValueId::new(source_value).unwrap()],
        ..Default::default()
    })
}

fn single_block_function(
    fixture: &SelectedIrFixture,
    slots: Vec<SelectedLocalStorageSlot>,
    virtual_registers: Vec<VirtualRegister>,
    instructions: Vec<SelectedInstruction>,
    terminator_id: u32,
) -> SelectedFunction {
    fixture.function_with_slots(
        slots,
        Vec::new(),
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            instructions,
            fixture.return_unit(terminator_id, 1),
        )],
    )
}

#[test]
fn licm_preserves_edge_transfer_and_tied_definitions_inside_loop() {
    let fixture = SelectedIrFixture::linux_x64();
    let virtual_registers = fixture.i64_registers(&[
        (0, entry_origin(0, 1)),
        (1, block_parameter_origin(4, 0, 2)),
        (2, result_origin(10, 3)),
        (3, result_origin(11, 4)),
        (4, result_origin(12, 5)),
    ]);
    let merge_binding = |argument: u32, source_value: u64| {
        register_value_binding_values(argument, source_value, 1, 2, signed_i64())
    };
    let mut function = fixture.function(
        virtual_registers,
        vec![
            // Block 0 (preheader) -> Block 1 (loop header)
            block_from_raw_ids(0, 1, vec![], fixture.jump(1, 1, 2, 1)),
            // Block 1 (loop header): branch -> Block 2 (const branch) or Block 3 (alt branch)
            block_from_raw_ids(
                1,
                2,
                vec![],
                fixture.branch_nonzero(
                    2,
                    successor_from_raw_ids(2, 3, 2),
                    successor_from_raw_ids(3, 4, 3),
                ),
            ),
            // Block 2: defines `edge_argument` (edge-transfer arg) and `hoisted_const` (plain loop-invariant)
            block_from_raw_ids(
                2,
                3,
                vec![
                    fixture.materialize_i64(10, 7, 2),
                    fixture.materialize_i64(12, 42, 4),
                ],
                fixture.jump_with_bindings(13, 4, 5, 4, vec![merge_binding(2, 3)]),
            ),
            // Block 3: defines `back_argument` -> Block 4
            block_from_raw_ids(
                3,
                4,
                vec![fixture.materialize_i64(11, 9, 3)],
                fixture.jump_with_bindings(14, 4, 5, 5, vec![merge_binding(3, 4)]),
            ),
            // Block 4 (merge inside loop): backedge to Block 1 or exit Block 5
            block_from_raw_ids(
                4,
                5,
                vec![],
                fixture.branch_nonzero(
                    15,
                    successor_from_raw_ids(1, 2, 6),
                    successor_from_raw_ids(5, 6, 7),
                ),
            ),
            // Block 5 (exit)
            block_from_raw_ids(5, 6, vec![], fixture.return_unit(16, 8)),
        ],
    );

    super::licm::hoist_loop_invariants(
        &mut function,
        &fixture.environment,
        fixture.vector_register_class(),
        |_| 0,
        |_| false,
    );

    // Plain `hoisted_const` moves to preheader Block 0, whereas `edge_argument` must
    // stay inside Block 2 so its live range never overlaps `p_merge` in Block 4.
    let preheader_ids: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.id)
        .collect();
    let block2_ids: Vec<_> = function.blocks[2]
        .instructions
        .iter()
        .map(|instruction| instruction.id)
        .collect();
    assert_eq!(preheader_ids, vec![SelectedInstructionId(12)]);
    assert_eq!(block2_ids, vec![SelectedInstructionId(10)]);
}

#[test]
fn folds_boolean_branches_for_immediate_one_not_chain_and_less_or_equal() {
    let fixture = SelectedIrFixture::linux_arm64();
    let compare_row = fixture.row(fixture.keys.compare_i64);
    let make_function = |instructions: Vec<SelectedInstruction>| {
        fixture.function(
            fixture.i64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, result_origin(1, 3)),
                (3, result_origin(3, 4)),
            ]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    instructions,
                    fixture.branch_nonzero(
                        5,
                        successor_from_raw_ids(1, 2, 1),
                        successor_from_raw_ids(2, 3, 2),
                    ),
                ),
                block_from_raw_ids(1, 2, vec![], fixture.return_unit(10, 3)),
                block_from_raw_ids(2, 3, vec![], fixture.return_unit(11, 4)),
            ],
        )
    };

    // Case 1: CompareI64 + MaterializeBooleanI64LessOrEqual -> BooleanNot -> CompareI64Immediate(1)
    // Double inversion cancels out: `true_is_when_zero` becomes false, yielding direct
    // `ConditionalBranchI64LessThan` with swapped operands `(v_rhs, v_lhs)`.
    let mut function_swap = make_function(vec![
        fixture.compare_i64(0, 0, 1),
        fixture.instruction(
            1,
            Kind::MaterializeBooleanI64LessOrEqual,
            fixture.keys.materialize_boolean,
            &[2],
        ),
        fixture.compare_zero(2, 2),
        fixture.instruction(
            3,
            Kind::MaterializeBooleanEqual,
            fixture.keys.materialize_boolean,
            &[3],
        ),
        fixture.compare_immediate(4, 3, IntegerValue::Unsigned(1)),
    ]);
    assert!(super::cleanup::fold_boolean_branches(
        &mut function_swap,
        &fixture.environment,
        |_| false
    ));
    assert_eq!(function_swap.blocks[0].instructions.len(), 1);
    let folded_compare = &function_swap.blocks[0].instructions[0];
    assert_eq!(folded_compare.kind, Kind::CompareI64);
    assert_eq!(
        folded_compare.operands[0].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        folded_compare.operands[1].virtual_register,
        VirtualRegisterId(0)
    );
    assert_eq!(
        folded_compare.operands[0].operand,
        compare_row.operands[0].operand
    );
    assert_eq!(
        folded_compare.operands[1].operand,
        compare_row.operands[1].operand
    );
    assert!(matches!(
        function_swap.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchI64LessThan {
            when_less: SelectedSuccessor {
                block: SelectedBlockId(2),
                ..
            },
            when_not_less: SelectedSuccessor {
                block: SelectedBlockId(1),
                ..
            },
            ..
        }
    ));

    // Case 2: CompareI64Immediate(15) + MaterializeBooleanU64LessOrEqual -> CompareI64Immediate(1)
    // Safe fallthrough inversion swaps `when_nonzero` and `when_zero`, bumping immediate to `16`.
    let mut function_bump = make_function(vec![
        fixture.compare_immediate(0, 0, IntegerValue::Unsigned(15)),
        fixture.instruction(
            1,
            Kind::MaterializeBooleanU64LessOrEqual,
            fixture.keys.materialize_boolean,
            &[2],
        ),
        fixture.compare_immediate(2, 2, IntegerValue::Unsigned(1)),
    ]);
    assert!(super::cleanup::fold_boolean_branches(
        &mut function_bump,
        &fixture.environment,
        |_| false
    ));
    assert_eq!(function_bump.blocks[0].instructions.len(), 1);
    assert_eq!(
        function_bump.blocks[0].instructions[0].kind,
        Kind::CompareI64Immediate {
            immediate: selected_instructions::SelectedInt64Immediate::unsigned(16),
        }
    );
    assert!(matches!(
        function_bump.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchU64LessThan {
            when_less: SelectedSuccessor {
                block: SelectedBlockId(2),
                ..
            },
            when_not_less: SelectedSuccessor {
                block: SelectedBlockId(1),
                ..
            },
            ..
        }
    ));
}

#[test]
fn scalar_unsigned_immediate_limit_queries_target_architecture() {
    let aarch64 = SelectedIrFixture::macos_arm64().environment;
    let x86_64 = SelectedIrFixture::linux_x64().environment;

    assert!(aarch64.admits_scalar_unsigned_immediate(4095));
    assert!(aarch64.admits_scalar_unsigned_immediate(4096));
    assert!(aarch64.admits_scalar_unsigned_immediate(4095 << 12));
    assert!(!aarch64.admits_scalar_unsigned_immediate(4097));
    assert!(!aarch64.admits_scalar_unsigned_immediate(4096 << 12));
    assert!(!aarch64.admits_scalar_unsigned_immediate(u64::MAX));

    assert!(x86_64.admits_scalar_unsigned_immediate(4096));
    assert!(x86_64.admits_scalar_unsigned_immediate(i32::MAX as u64));
    assert!(!x86_64.admits_scalar_unsigned_immediate(i32::MAX as u64 + 1));
}

/// `ScalarFloatCompareFlags` has no explicit `Def` operand (only implicit `nzcv`),
/// so `dce_and_copy_prop` must never delete it or the float arithmetic feeding it.
/// Regression test for `#10009` miscompiling sequential AArch64 `fcmp` + `b.lo`
/// branches (e.g. `sin_f64_unchecked::reduce`).
#[test]
fn dce_preserves_scalar_float_compare_flags_before_conditional_branches() {
    use selected_instructions::{IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation};
    use semantic_vocabulary::IeeeFloatFormat;

    let fixture = SelectedIrFixture::macos_arm64();
    let float_compare_key = fixture.keys.scalar_float_compare_flags.unwrap();
    let float_binary_key = fixture.keys.scalar_float_binary_reg.unwrap();
    let vector_class = fixture.row(float_compare_key).operands[0].class;
    let f64_type = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let float_multiply = Kind::ScalarFloatBinaryReg {
        form: IeeeFloatArithmeticForm {
            operation: IeeeFloatArithmeticOperation::Multiply,
            format: IeeeFloatFormat::Binary64,
        },
    };
    let float_compare = Kind::ScalarFloatCompareFlags {
        format: IeeeFloatFormat::Binary64,
    };
    let branch_less = |id: u32, less: u32, not_less: u32| {
        fixture.branch_u64_less_than(
            id,
            successor_from_raw_ids(less, u64::from(less + 1), u64::from(id * 2)),
            successor_from_raw_ids(not_less, u64::from(not_less + 1), u64::from(id * 2 + 1)),
        )
    };

    // Block 0: hi = pi * k; dead = x * pi; fcmp(k, 1.0); b.lo -> Block 2 else Block 1
    // Block 1: fcmp(hi, x); b.lo -> Block 0 (loop) else Block 2
    // Block 2: return
    let virtual_registers = [
        (0, entry_origin(0, 1)),
        (1, entry_origin(1, 2)),
        (2, entry_origin(2, 3)),
        (3, entry_origin(3, 4)),
        (4, result_origin(0, 5)),
        (5, result_origin(1, 6)),
    ]
    .into_iter()
    .map(|(id, origin)| {
        plain_virtual_register(VirtualRegisterId(id), vector_class, f64_type, origin)
    })
    .collect();

    let mut function = fixture.function(
        virtual_registers,
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.instruction(0, float_multiply, float_binary_key, &[2, 1, 4]),
                    fixture.instruction(1, float_multiply, float_binary_key, &[0, 2, 5]),
                    fixture.instruction(2, float_compare, float_compare_key, &[1, 3]),
                ],
                branch_less(10, 2, 1),
            ),
            block_from_raw_ids(
                1,
                2,
                vec![fixture.instruction(3, float_compare, float_compare_key, &[4, 0])],
                branch_less(11, 0, 2),
            ),
            block_from_raw_ids(2, 3, vec![], fixture.return_unit(12, 30)),
        ],
    );

    run_empty_dce(&mut function);

    // Block 0 must keep `hi = pi * k` and `fcmp(k, 1.0)`, while dropping `dead = x * pi`.
    assert_eq!(function.blocks[0].instructions.len(), 2);
    assert_eq!(
        function.blocks[0].instructions[0].id,
        SelectedInstructionId(0)
    );
    assert_eq!(function.blocks[0].instructions[1].kind, float_compare);
    // Block 1 must keep `fcmp(hi, x)`.
    assert_eq!(function.blocks[1].instructions.len(), 1);
    assert_eq!(function.blocks[1].instructions[0].kind, float_compare);
}

#[test]
fn dce_eliminates_dead_frame_address_and_edge_copy_by_transferring_provenance_to_block_host() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};

    let fixture = SelectedIrFixture::macos_arm64();
    let vector_class = fixture.vector_register_class();
    let slot = inlined_slot(0, 0);
    let frame_address_operation = OperationId::new(10).unwrap();
    let continuation_operation = OperationId::new(11).unwrap();
    let folded_edge = EdgeId::new(7).unwrap();
    let block0_source = BlockId::new(1).unwrap();

    let virtual_registers = vec![
        fixture.i64_register(0, entry_origin(0, 1)),
        fixture.i64_register(1, entry_origin(1, 2)),
        fixture.i64_register(2, result_origin(0, 3)),
        fixture.i64_register(3, result_origin(1, 4)),
        plain_virtual_register(
            VirtualRegisterId(4),
            vector_class,
            unsigned_u128(),
            result_origin(2, 5),
        ),
        plain_virtual_register(
            VirtualRegisterId(5),
            vector_class,
            unsigned_u128(),
            result_origin(3, 6),
        ),
    ];

    let mut function = fixture.function_with_slots(
        vec![local_storage_slot(slot, 16, 16)],
        Vec::new(),
        virtual_registers,
        vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block0_source),
                instructions: vec![
                    // Dead FrameAddress carrying work provenance, read only by dead_edge_copy.
                    fixture.instruction_with_provenance(
                        0,
                        Kind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot).into(),
                            byte_offset: 0,
                        },
                        fixture.keys.frame_address.unwrap(),
                        &[2],
                        SelectedInstructionProvenance::from_data(
                            SelectedInstructionProvenanceData {
                                operations: vec![frame_address_operation],
                                work: vec![WorkSettlement {
                                    site: PsiProvenance::Operation(frame_address_operation),
                                    units: 1,
                                }],
                                ..Default::default()
                            },
                        ),
                    ),
                    // Dead CopyI64 carrying edge provenance (as emitted by EdgeTransfer folding).
                    fixture.instruction_with_provenance(
                        1,
                        Kind::CopyI64,
                        fixture.keys.copy_i64,
                        &[2, 3],
                        SelectedInstructionProvenance::from_data(
                            SelectedInstructionProvenanceData {
                                edges: vec![folded_edge],
                                ..Default::default()
                            },
                        ),
                    ),
                    // Live promoted NEON instructions that serve as the block provenance host.
                    fixture.instruction(
                        2,
                        Kind::PackedLoad128 { byte_offset: 0 },
                        fixture.keys.packed_load_128.unwrap(),
                        &[0, 4],
                    ),
                    fixture.instruction(
                        3,
                        Kind::PackedAddI16x8Reg,
                        fixture.keys.packed_add_i16x8_reg.unwrap(),
                        &[4, 4, 5],
                    ),
                    fixture.instruction(
                        4,
                        Kind::PackedStore128 { byte_offset: 0 },
                        fixture.keys.packed_store_128.unwrap(),
                        &[1, 5],
                    ),
                ],
                // OperationContinuation terminator forbids attaching work/edges to the terminator.
                terminator: SelectedTerminator::Jump {
                    instruction: instruction_with_provenance(
                        SelectedInstructionId(5),
                        Kind::Jump,
                        fixture.keys.jump,
                        Default::default(),
                        SelectedInstructionProvenance::from_data(
                            SelectedInstructionProvenanceData {
                                operations: vec![continuation_operation],
                                ..Default::default()
                            },
                        ),
                    ),
                    successor: SelectedSuccessor {
                        block: SelectedBlockId(1),
                        role: SelectedSuccessorRole::OperationContinuation {
                            operation: continuation_operation,
                        },
                        source_target: block0_source,
                        psi_edge: None,
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Operation {
                    source: block0_source,
                    operation: continuation_operation,
                },
                instructions: vec![],
                terminator: fixture.return_unit(6, 8),
            },
        ],
    );

    run_empty_dce(&mut function);

    assert!(
        function.blocks[0]
            .instructions
            .iter()
            .all(|instruction| !matches!(
                instruction.kind,
                Kind::FrameAddress { .. } | Kind::CopyI64
            )),
        "both dead CopyI64 (edge provenance) and dead FrameAddress (work provenance) must be eliminated"
    );
    // Terminator must remain clean (empty work and edges) for OperationContinuation validity.
    let SelectedTerminator::Jump {
        instruction: terminator_inst,
        ..
    } = &function.blocks[0].terminator
    else {
        panic!("expected Jump terminator");
    };
    assert!(terminator_inst.provenance.work_slice().is_empty());
    assert!(terminator_inst.provenance.edges_slice().is_empty());
    // Surviving host instruction must carry both the transferred work and folded edge.
    let host = function.blocks[0].instructions.last().unwrap();
    assert!(host.provenance.edges_slice().contains(&folded_edge));
    assert!(
        host.provenance
            .operations_slice()
            .contains(&frame_address_operation)
    );
    assert_eq!(host.provenance.work_slice().len(), 1);
}

#[test]
fn gpr_pair_vec_lane_provenance_cleared_across_call_prevents_vector_live_across_call() {
    let fixture = SelectedIrFixture::macos_arm64();
    let vector_class = fixture.vector_register_class();
    let virtual_registers = vec![
        fixture.i64_register(0, entry_origin(0, 1)),
        fixture.i64_register(1, entry_origin(1, 2)),
        plain_virtual_register(
            VirtualRegisterId(2),
            vector_class,
            unsigned_u128(),
            result_origin(0, 3),
        ),
        fixture.i64_register(3, result_origin(1, 4)),
        fixture.i64_register(4, result_origin(2, 5)),
        plain_virtual_register(
            VirtualRegisterId(5),
            vector_class,
            unsigned_u128(),
            result_origin(4, 6),
        ),
    ];
    let instructions = vec![
        fixture.instruction(
            0,
            Kind::PackedLoad128 { byte_offset: 0 },
            fixture.keys.packed_load_128.unwrap(),
            &[0, 2],
        ),
        fixture.instruction(
            1,
            Kind::PackedToGpr64,
            fixture.keys.packed_to_gpr64.unwrap(),
            &[2, 3],
        ),
        fixture.instruction(
            2,
            Kind::PackedHighToGpr64,
            fixture.keys.packed_high_to_gpr64.unwrap(),
            &[2, 4],
        ),
        fixture.instruction(
            3,
            Kind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(2).unwrap(),
                ),
            },
            fixture.keys.call_unit[0],
            &[],
        ),
        fixture.instruction(
            4,
            Kind::PackedFromGpr64Pair,
            fixture.keys.packed_from_gpr64_pair.unwrap(),
            &[3, 4, 5],
        ),
        fixture.instruction(
            5,
            Kind::PackedStore128 { byte_offset: 0 },
            fixture.keys.packed_store_128.unwrap(),
            &[1, 5],
        ),
    ];

    let mut functions = vec![single_block_function(
        &fixture,
        vec![],
        virtual_registers,
        instructions,
        6,
    )];
    promote_and_simplify(&mut functions, &fixture.environment).unwrap();

    let kinds: Vec<_> = functions[0].blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(
        kinds
            .iter()
            .any(|kind| matches!(kind, Kind::PackedFromGpr64Pair)),
        "PackedFromGpr64Pair after CallUnit must not be folded back to pre-call VECTOR128 register: {kinds:?}"
    );
}

#[test]
fn dead_local_store_elimination_preserves_stores_read_by_direct_frame_loads() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let slot = inlined_slot(0, 0);
        let run_case = |read_back: bool| -> Vec<Kind> {
            let mut virtual_registers = fixture.i64_registers(&[
                (1, entry_origin(0, 1)),
                (2, entry_origin(1, 2)),
                (3, entry_origin(2, 3)),
            ]);
            let mut instructions = vec![
                fixture.instruction(
                    1,
                    Kind::Store64 {
                        slot: FrameStorageSlotId::Local(slot).into(),
                        byte_offset: 0,
                    },
                    fixture.keys.store64.unwrap(),
                    &[2],
                ),
                fixture.instruction(
                    2,
                    Kind::Store32Frame {
                        slot: FrameStorageSlotId::Local(slot).into(),
                        byte_offset: 8,
                    },
                    fixture.keys.store32_frame.unwrap(),
                    &[3],
                ),
            ];
            if read_back {
                virtual_registers.extend(
                    fixture.i64_registers(&[(4, result_origin(3, 4)), (5, result_origin(4, 5))]),
                );
                instructions.extend([
                    fixture.load64_local(3, slot, 0, 4),
                    fixture.load32_local(4, slot, 8, 5),
                    fixture.instruction(
                        5,
                        Kind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        fixture.keys.store.unwrap(),
                        &[1, 4],
                    ),
                    fixture.instruction(
                        6,
                        Kind::Store {
                            byte_offset: 8,
                            byte_size: 4,
                        },
                        fixture.keys.store.unwrap(),
                        &[1, 5],
                    ),
                ]);
            }
            let mut functions = vec![single_block_function(
                &fixture,
                vec![local_storage_slot(slot, 16, 8)],
                virtual_registers,
                instructions,
                7,
            )];
            promote_and_simplify(&mut functions, &fixture.environment).unwrap();
            functions[0].blocks[0]
                .instructions
                .iter()
                .map(|instruction| instruction.kind)
                .collect()
        };

        // Positive twin: direct frame loads keep the preceding local stores live.
        let live_kinds = run_case(true);
        assert!(
            live_kinds
                .iter()
                .any(|kind| matches!(kind, Kind::Store64 { byte_offset: 0, .. })),
            "{target:?}: Store64 read by Load64Frame must not be deleted as dead: {live_kinds:?}"
        );
        assert!(
            live_kinds
                .iter()
                .any(|kind| matches!(kind, Kind::Store32Frame { byte_offset: 8, .. })),
            "{target:?}: Store32Frame read by Load32Frame must not be deleted as dead: {live_kinds:?}"
        );

        // Negative twin: local stores with no subsequent direct or indirect read are dead.
        let dead_kinds = run_case(false);
        assert!(
            !dead_kinds
                .iter()
                .any(|kind| matches!(kind, Kind::Store64 { .. })),
            "{target:?}: unread Store64 should still be eliminated: {dead_kinds:?}"
        );
        assert!(
            !dead_kinds
                .iter()
                .any(|kind| matches!(kind, Kind::Store32Frame { .. })),
            "{target:?}: unread Store32Frame should still be eliminated: {dead_kinds:?}"
        );
    }
}

/// `normalize_baseline_addressing` must defer folding when
/// `SelectedPackedVectorPromotion` is selected so `FrameAddress + Load`
/// stays canonical for scalar replacement and dead local store elimination,
/// while still folding baseline builds that do not select promotion.
#[test]
fn baseline_addressing_defers_for_packed_promotion_so_local_slots_promote_while_baseline_folds() {
    use optimization_core::{Optimization, OptimizationSelections, OptimizationUnitIdentity};
    use selected_instructions::SelectedProgram;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let slot = inlined_slot(0, 0);
        let make_program = || {
            let function = single_block_function(
                &fixture,
                vec![local_storage_slot(slot, 8, 8)],
                fixture.i64_registers(&[
                    (0, entry_origin(0, 1)),
                    (1, entry_origin(1, 2)),
                    (2, result_origin(2, 3)),
                    (3, result_origin(3, 4)),
                ]),
                vec![
                    fixture.instruction(
                        1,
                        Kind::Store64 {
                            slot: FrameStorageSlotId::Local(slot).into(),
                            byte_offset: 0,
                        },
                        fixture.keys.store64.unwrap(),
                        &[1],
                    ),
                    fixture.instruction(
                        2,
                        Kind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot).into(),
                            byte_offset: 0,
                        },
                        fixture.keys.frame_address.unwrap(),
                        &[2],
                    ),
                    fixture.instruction(
                        3,
                        Kind::Load64 { byte_offset: 0 },
                        fixture.keys.load64.unwrap(),
                        &[2, 3],
                    ),
                    fixture.instruction(
                        4,
                        Kind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        fixture.keys.store.unwrap(),
                        &[0, 3],
                    ),
                ],
                5,
            );
            let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
            plan.target = target;
            plan.entry = function.machine;
            plan.functions = vec![function].into();
            SelectedProgram {
                work_schedule: plan.work_schedule,
                plan: Arc::new(plan),
                optimization_unit: OptimizationUnitIdentity::from_bytes([9; 32]),
            }
        };

        // Positive twin: when SelectedPackedVectorPromotion is selected (even
        // alongside SelectedScalarCleanup), normalize_baseline_addressing
        // leaves FrameAddress + Load64 canonical so promote_and_simplify
        // eliminates the entire local-slot round-trip.
        let mut promoted = make_program();
        let promoted_selections = OptimizationSelections::new([
            Optimization::SelectedPackedVectorPromotion,
            Optimization::SelectedScalarCleanup,
        ])
        .unwrap();
        crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
            &mut promoted,
            &fixture.environment,
            &promoted_selections,
        )
        .unwrap();
        assert!(
            !promoted.plan.functions[0].blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(instruction.kind, Kind::Load64Frame { .. })),
            "{target:?}: normalize_baseline_addressing must defer Load64Frame folding when SelectedPackedVectorPromotion is selected"
        );
        let mut functions: Vec<_> = promoted.plan.functions.iter().cloned().collect();
        promote_and_simplify(&mut functions, &fixture.environment).unwrap();
        let kinds: Vec<_> = functions[0].blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        assert!(
            !kinds.iter().any(|kind| matches!(
                kind,
                Kind::Store64 { .. }
                    | Kind::FrameAddress { .. }
                    | Kind::Load64 { .. }
                    | Kind::Load64Frame { .. }
            )),
            "{target:?}: promote_and_simplify should eliminate the local-slot round-trip: {kinds:?}"
        );
        assert_eq!(
            functions[0].blocks[0].instructions.len(),
            1,
            "{target:?}: only the external store should survive: {kinds:?}"
        );

        // Empty selection twin: leaves FrameAddress + Load64 literally untouched.
        let mut empty = make_program();
        let before_empty = Arc::clone(&empty.plan);
        crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
            &mut empty,
            &fixture.environment,
            &OptimizationSelections::default(),
        )
        .unwrap();
        assert!(
            Arc::ptr_eq(&before_empty, &empty.plan),
            "{target:?}: empty selection must skip normalize_baseline_addressing"
        );

        // Opt-in twin: SelectedScalarCleanup without SelectedPackedVectorPromotion
        // folds FrameAddress + Load64 into Load64Frame.
        let mut cleanup = make_program();
        let cleanup_selections =
            OptimizationSelections::new([Optimization::SelectedScalarCleanup]).unwrap();
        crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
            &mut cleanup,
            &fixture.environment,
            &cleanup_selections,
        )
        .unwrap();
        assert!(
            cleanup.plan.functions[0].blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(instruction.kind, Kind::Load64Frame { .. })),
            "{target:?}: SelectedScalarCleanup without SelectedPackedVectorPromotion must fold FrameAddress + Load64 into Load64Frame"
        );
    }
}

#[test]
fn entry_block_dead_zero_init_elides_full_overwrite_before_escape_and_preserves_partial_or_read() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let zero_vector_key = fixture
            .keys
            .packed_materialize_zero
            .expect("packed zero key");
        let packed_store_key = fixture.keys.packed_store_128.expect("packed store128 key");
        let vector_class = fixture.row(zero_vector_key).operands[0].class;
        let slot = inlined_slot(0, 0);

        let make_function = |overwrite_all: bool, intervening_read: bool| {
            let mut virtual_registers = fixture.i64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, entry_origin(2, 3)),
                (3, entry_origin(3, 4)),
                (4, entry_origin(4, 5)),
                (5, result_origin(1, 6)),
            ]);
            virtual_registers.push(plain_virtual_register(
                VirtualRegisterId(6),
                vector_class,
                signed_i64(),
                result_origin(2, 7),
            ));
            let mut instructions = vec![
                fixture.instruction(
                    1,
                    Kind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot).into(),
                        byte_offset: 0,
                    },
                    fixture.keys.frame_address.unwrap(),
                    &[5],
                ),
                fixture.instruction(2, Kind::PackedMaterializeZero, zero_vector_key, &[6]),
                fixture.instruction(
                    3,
                    Kind::PackedStore128 { byte_offset: 0 },
                    packed_store_key,
                    &[5, 6],
                ),
            ];
            if intervening_read {
                virtual_registers.push(fixture.i64_register(7, result_origin(20, 8)));
                instructions.push(fixture.instruction(
                    20,
                    Kind::Load64 { byte_offset: 8 },
                    fixture.keys.load64.unwrap(),
                    &[5, 7],
                ));
                instructions.push(fixture.instruction(
                    21,
                    Kind::Store {
                        byte_offset: 8,
                        byte_size: 8,
                    },
                    fixture.keys.store.unwrap(),
                    &[0, 7],
                ));
            }
            for (index, (byte_offset, value_register)) in
                [(0, 1), (4, 2), (8, 3)].into_iter().enumerate()
            {
                instructions.push(fixture.instruction(
                    4 + index as u32,
                    Kind::Store {
                        byte_offset,
                        byte_size: 4,
                    },
                    fixture.keys.store.unwrap(),
                    &[5, value_register],
                ));
            }
            if overwrite_all {
                instructions.push(fixture.instruction(
                    7,
                    Kind::Store {
                        byte_offset: 12,
                        byte_size: 4,
                    },
                    fixture.keys.store.unwrap(),
                    &[5, 4],
                ));
            }
            // Escape `slot_pointer` by storing the address itself to external memory.
            instructions.push(fixture.instruction(
                8,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                fixture.keys.store.unwrap(),
                &[0, 5],
            ));
            single_block_function(
                &fixture,
                vec![local_storage_slot(slot, 16, 16)],
                virtual_registers,
                instructions,
                99,
            )
        };

        // Positive: all 16 bytes overwritten before escape -> zero-init elided.
        let mut full = vec![make_function(true, false)];
        promote_and_simplify(&mut full, &fixture.environment).unwrap();
        assert!(
            !full[0].blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(
                    instruction.kind,
                    Kind::PackedMaterializeZero
                        | Kind::PackedStore128 { .. }
                        | Kind::PackedStore128Frame { .. }
                )),
            "{target:?}: fully overwritten local slot should elide dead zero-init: {:?}",
            full[0].blocks[0]
                .instructions
                .iter()
                .map(|instruction| instruction.kind)
                .collect::<Vec<_>>()
        );

        // Negative twin 1: partial overwrite (12 of 16 bytes) -> zero-init preserved.
        let mut partial = vec![make_function(false, false)];
        promote_and_simplify(&mut partial, &fixture.environment).unwrap();
        assert!(
            partial[0].blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(
                    instruction.kind,
                    Kind::PackedStore128 { .. } | Kind::PackedStore128Frame { .. }
                )),
            "{target:?}: partially overwritten local slot must keep zero-init"
        );

        // Negative twin 2: intervening read before overwrite -> zero-init preserved.
        let mut read_before = vec![make_function(true, true)];
        promote_and_simplify(&mut read_before, &fixture.environment).unwrap();
        assert!(
            read_before[0].blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(
                    instruction.kind,
                    Kind::PackedStore128 { .. } | Kind::PackedStore128Frame { .. }
                )),
            "{target:?}: intervening read before overwrite must keep zero-init"
        );
    }
}

#[test]
fn unknown_slot_does_not_alias_unknown_gpr_via_match_gpr32_lane() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let slot_a = inlined_slot(0, 0);
        let slot_b = inlined_slot(0, 1);

        let virtual_registers = vec![
            fixture.i64_register(1, entry_origin(0, 1)),
            fixture.i64_register(2, result_origin(1, 2)),
            fixture.i64_register(3, result_origin(2, 3)),
            fixture.i64_register(4, result_origin(3, 4)),
            plain_virtual_register(
                VirtualRegisterId(5),
                fixture.vector_register_class(),
                signed_i64(),
                result_origin(4, 5),
            ),
        ];
        // Loading 8 bytes from uninitialized/unknown `slot_b` records
        // `[SymByte::Unknown; 8]` in `gpr_bytes[unrelated_gpr]`. Loading 16
        // bytes from unknown `slot_a` must read `slot_a` via `PackedLoad128`
        // rather than matching `[SymByte::Unknown; 4]` lanes against
        // `unrelated_gpr` and splatting it via `PackedFromGpr64Pair`.
        let instructions = vec![
            fixture.instruction(
                1,
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_a).into(),
                    byte_offset: 0,
                },
                fixture.keys.frame_address.unwrap(),
                &[2],
            ),
            fixture.instruction(
                2,
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_b).into(),
                    byte_offset: 0,
                },
                fixture.keys.frame_address.unwrap(),
                &[3],
            ),
            fixture.instruction(
                3,
                Kind::Load64 { byte_offset: 0 },
                fixture.keys.load64.unwrap(),
                &[3, 4],
            ),
            fixture.instruction(
                4,
                Kind::PackedLoad128 { byte_offset: 0 },
                fixture.keys.packed_load_128.unwrap(),
                &[2, 5],
            ),
            fixture.instruction(
                5,
                Kind::PackedStore128 { byte_offset: 0 },
                fixture.keys.packed_store_128.unwrap(),
                &[1, 5],
            ),
        ];

        let mut functions = vec![single_block_function(
            &fixture,
            vec![
                local_storage_slot(slot_a, 16, 16),
                local_storage_slot(slot_b, 16, 16),
            ],
            virtual_registers,
            instructions,
            6,
        )];
        promote_and_simplify(&mut functions, &fixture.environment).unwrap();
        let kinds: Vec<_> = functions[0].blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        assert!(
            !kinds.contains(&Kind::PackedFromGpr64Pair),
            "{target:?}: unknown local slot must not alias unrelated unknown GPR via PackedFromGpr64Pair: {kinds:?}"
        );
        assert!(
            kinds.iter().any(|kind| matches!(
                kind,
                Kind::PackedLoad128 { .. } | Kind::PackedLoad128Frame { .. }
            )),
            "{target:?}: unknown local slot must still be loaded from memory: {kinds:?}"
        );
    }
}

#[test]
fn dce_and_copy_prop_preserves_normalized_foreign_call_scalar_home_producer_copy() {
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape};

    let fixture = SelectedIrFixture::for_target(NativeTarget::windows_x64());
    let u32_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let shape = ValueShape::integer(4, 4);
    let boundary_entry_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        CallingPolicy::MicrosoftX64,
        &CallSignature {
            parameters: vec![shape],
            result: None,
        },
    )
    .unwrap()
    .plan()
    .clone();
    let placement = boundary_entry_plan.call.parameters[0].clone();

    let pinned_operation = OperationId::new(8).unwrap();
    let unpinned_operation = OperationId::new(9).unwrap();
    let foreign_operation = OperationId::new(10).unwrap();
    let add_operation = OperationId::new(11).unwrap();

    let virtual_registers = vec![
        fixture.i64_register(0, entry_origin(0, 7)),
        fixture.gpr_register(1, u32_type, result_origin(0, 9)),
        fixture.gpr_register(2, u32_type, result_origin(1, 9)),
        fixture.i64_register(3, result_origin(3, 10)),
        fixture.i64_register(4, result_origin(4, 11)),
    ];

    let instructions = vec![
        // Narrowing exact-cast CopyI64 pinned as a NormalizedForeignCall scalar home.
        fixture.instruction_with_provenance(
            0,
            Kind::CopyI64,
            fixture.keys.copy_i64,
            &[0, 1],
            provenance_with_operation_and_value(pinned_operation, 9),
        ),
        // Foreign-call argument transport CopyI64 reading `v_pinned`.
        fixture.instruction_with_provenance(
            1,
            Kind::CopyI64,
            fixture.keys.copy_i64,
            &[1, 2],
            provenance_with_operation_and_value(foreign_operation, 9),
        ),
        instruction_with_provenance(
            SelectedInstructionId(2),
            Kind::NormalizedForeignCall {
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                ordinal: 0,
            },
            fixture.keys.return_unit,
            vec![plain_register_operand(
                0,
                VirtualRegisterId(2),
                RegisterOperandAccess::Use,
                fixture.gpr_class,
            )]
            .into(),
            provenance_with_operation_and_value(foreign_operation, 9),
        ),
        // Unrelated CopyI64 that should still copy-propagate into the add below.
        fixture.instruction_with_provenance(
            3,
            Kind::CopyI64,
            fixture.keys.copy_i64,
            &[0, 3],
            provenance_with_operation_and_value(unpinned_operation, 10),
        ),
        fixture.instruction_with_provenance(
            4,
            Kind::WrappingAddI64,
            fixture.keys.add_i64,
            &[3, 0, 4],
            provenance_with_operation_and_value(add_operation, 11),
        ),
    ];

    let mut function = single_block_function(&fixture, vec![], virtual_registers, instructions, 5);
    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::PeByName {
            library: b"kernel32.dll".to_vec(),
            export: b"ReadFile".to_vec(),
        },
        target::TargetProfile::WindowsX64,
    )
    .unwrap();
    Arc::make_mut(&mut function.contracts)
        .normalized_foreign_calls
        .push(build_normalized_foreign_call(
            2,
            foreign_operation,
            boundary_entry_plan,
            locator,
            "ReadFile",
            vec![target_vocabulary::TargetUnitScalarCallArgument {
                parameter_index: 0,
                source: target_vocabulary::TargetUnitScalarArgumentSource::Home(
                    target_vocabulary::TargetUnitScalarHomeRequirement {
                        defining_operation: pinned_operation,
                        source_value: ValueId::new(9).unwrap(),
                        scalar_type: u32_type,
                        shape,
                    },
                ),
                placement,
            }],
            target_vocabulary::TargetBoundaryResult::Unit,
        ));

    // Give the arithmetic after the call a live result. The graph can
    // eliminate its copy, but must keep the identical-looking home and
    // argument transport before the call.
    let mut selected = function.clone();
    selected.blocks[0].terminator = fixture.return_scalar(5, 4, 1);
    promote_and_simplify(std::slice::from_mut(&mut selected), &fixture.environment).unwrap();
    assert_eq!(selected.blocks[0].instructions.len(), 4);
    assert_eq!(
        selected.blocks[0].instructions[..3],
        function.blocks[0].instructions[..3]
    );
    assert_eq!(
        selected.normalized_foreign_calls,
        function.normalized_foreign_calls
    );

    run_dce_without_store_forwarding(&mut function);

    let block_instructions = &function.blocks[0].instructions;
    let pinned_copy = block_instructions
        .iter()
        .find(|instruction| instruction.id == SelectedInstructionId(0))
        .expect("foreign-call scalar home producer CopyI64 must survive DCE and copy propagation");
    assert_eq!(
        pinned_copy.provenance.operations_slice(),
        vec![pinned_operation]
    );
    let argument_transport = block_instructions
        .iter()
        .find(|instruction| instruction.id == SelectedInstructionId(1))
        .expect("foreign-call argument transport CopyI64 must remain");
    assert_eq!(
        argument_transport.operands[0].virtual_register,
        VirtualRegisterId(1),
        "foreign-call argument transport must still read the pinned scalar home producer"
    );
    assert!(
        !block_instructions
            .iter()
            .any(|instruction| instruction.id == SelectedInstructionId(3)),
        "unrelated CopyI64 should still be copy-propagated and eliminated"
    );
}

#[test]
fn aarch64_atomic_and_fence_barriers_block_cse_dse_and_licm() {
    use selected_instructions::{AtomicForm, AtomicOperation, AtomicWidth};

    let load64_form = AtomicForm {
        operation: AtomicOperation::Load,
        width: AtomicWidth::Bits64,
    };
    let store64_form = AtomicForm {
        operation: AtomicOperation::Store,
        width: AtomicWidth::Bits64,
    };

    for target in [NativeTarget::linux_arm64(), NativeTarget::macos_arm64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let atomic_load_key = fixture.keys.atomic_load.expect("aarch64 atomic_load key");
        let atomic_store_key = fixture.keys.atomic_store.expect("aarch64 atomic_store key");
        let atomic_fence_key = fixture.keys.atomic_fence.expect("aarch64 atomic_fence key");
        let store_key = fixture.keys.store.expect("aarch64 store key");
        let address_offset_key = fixture
            .keys
            .address_offset
            .expect("aarch64 address_offset key");

        let virtual_registers = fixture.i64_registers(&[
            (1, entry_origin(0, 1)),
            (2, entry_origin(1, 2)),
            (3, entry_origin(2, 3)),
            (4, result_origin(1, 4)),
            (5, result_origin(3, 5)),
            (6, result_origin(4, 6)),
            (7, result_origin(5, 7)),
        ]);
        let instructions = vec![
            fixture.instruction(
                1,
                Kind::AddressOffset { byte_offset: 16 },
                address_offset_key,
                &[1, 4],
            ),
            fixture.instruction(2, Kind::AtomicFence, atomic_fence_key, &[]),
            fixture.instruction(
                3,
                Kind::AddressOffset { byte_offset: 16 },
                address_offset_key,
                &[1, 5],
            ),
            fixture.instruction(
                4,
                Kind::AtomicAccess { form: load64_form },
                atomic_load_key,
                &[4, 6],
            ),
            fixture.instruction(
                5,
                Kind::AtomicAccess { form: load64_form },
                atomic_load_key,
                &[5, 7],
            ),
            fixture.instruction(
                6,
                Kind::AtomicAccess { form: store64_form },
                atomic_store_key,
                &[1, 2],
            ),
            fixture.instruction(
                7,
                Kind::AtomicAccess { form: store64_form },
                atomic_store_key,
                &[1, 3],
            ),
            fixture.instruction(
                8,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                &[1, 6],
            ),
            fixture.instruction(
                9,
                Kind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                &[1, 7],
            ),
        ];

        let mut functions = vec![single_block_function(
            &fixture,
            Vec::new(),
            virtual_registers,
            instructions,
            99,
        )];
        promote_and_simplify(&mut functions, &fixture.environment).unwrap();

        let remaining = &functions[0].blocks[0].instructions;
        let atomic_load_count = remaining
            .iter()
            .filter(|instruction| instruction.kind == Kind::AtomicAccess { form: load64_form })
            .count();
        let atomic_store_count = remaining
            .iter()
            .filter(|instruction| instruction.kind == Kind::AtomicAccess { form: store64_form })
            .count();
        let fence_count = remaining
            .iter()
            .filter(|instruction| instruction.kind == Kind::AtomicFence)
            .count();
        assert_eq!(
            atomic_load_count, 2,
            "both AtomicAccess(Load) instructions must survive CSE/DCE on {target:?}"
        );
        assert_eq!(
            atomic_store_count, 2,
            "both AtomicAccess(Store) instructions must survive DSE/DCE on {target:?}"
        );
        assert_eq!(
            fence_count, 1,
            "AtomicFence must survive CSE/DCE on {target:?}"
        );
    }
}

#[test]
fn dce_does_not_attach_dead_obligations_to_foreign_call_result_normalization() {
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape};
    use semantic_vocabulary::ObligationId;

    let fixture = SelectedIrFixture::linux_arm64();
    let shape = ValueShape::integer(8, 8);
    let boundary_entry_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        CallingPolicy::Aapcs64,
        &CallSignature {
            parameters: Vec::new(),
            result: Some(shape),
        },
    )
    .unwrap()
    .plan()
    .clone();

    let dead_operation = OperationId::new(22).unwrap();
    let foreign_operation = OperationId::new(34).unwrap();
    let dead_obligation = ObligationId::new(1).unwrap();
    let return_value = ValueId::new(31).unwrap();

    let virtual_registers = fixture.i64_registers(&[
        (0, result_origin(0, 20)),
        (1, result_origin(1, 31)),
        (2, result_origin(2, 31)),
    ]);

    let instructions = vec![
        // Dead instruction with an obligation in a ConditionalBranch block;
        // DCE prefers a non-call host over the branch terminator, but must
        // refuse the foreign-call result normalization CopyI64.
        fixture.instruction_with_provenance(
            0,
            Kind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::signed(3),
            },
            fixture.keys.materialize_i64,
            &[0],
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![dead_operation],
                obligations: vec![dead_obligation],
                ..Default::default()
            }),
        ),
        instruction_with_provenance(
            SelectedInstructionId(1),
            Kind::NormalizedForeignCall {
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                ordinal: 0,
            },
            fixture.keys.return_unit,
            vec![plain_register_operand(
                0,
                VirtualRegisterId(1),
                RegisterOperandAccess::Def,
                fixture.gpr_class,
            )]
            .into(),
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![foreign_operation],
                ..Default::default()
            }),
        ),
        // Scalar result normalization CopyI64: Stage 09 requires provenance.operations == [foreign_operation].
        fixture.instruction_with_provenance(
            2,
            Kind::CopyI64,
            fixture.keys.copy_i64,
            &[1, 2],
            provenance_with_operation_and_value(foreign_operation, 31),
        ),
    ];

    let branch_instruction = instruction_from_constraint_row(
        SelectedInstructionId(3),
        Kind::ConditionalBranchZero,
        fixture.keys.conditional_branch,
        vec![plain_register_operand(
            0,
            VirtualRegisterId(2),
            RegisterOperandAccess::Use,
            fixture.gpr_class,
        )]
        .into(),
        fixture.row(fixture.keys.conditional_branch),
    );
    let make_return_block = |id: u32, instruction_id: u32| {
        block_from_raw_ids(
            id,
            u64::from(id) + 1,
            Vec::new(),
            fixture.return_unit(instruction_id, u64::from(id) + 10),
        )
    };
    let mut function = fixture.function(
        virtual_registers,
        vec![
            block_from_raw_ids(
                0,
                1,
                instructions,
                SelectedTerminator::ConditionalBranchZero {
                    instruction: branch_instruction,
                    when_zero: semantic_successor(
                        SelectedBlockId(1),
                        BlockId::new(2).unwrap(),
                        None,
                    ),
                    when_nonzero: semantic_successor(
                        SelectedBlockId(2),
                        BlockId::new(3).unwrap(),
                        None,
                    ),
                },
            ),
            make_return_block(1, 4),
            make_return_block(2, 5),
        ],
    );

    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::ElfVersioned {
            object: b"libX11.so.6".to_vec(),
            symbol: b"XGetImage".to_vec(),
            version: Vec::new(),
        },
        target::TargetProfile::LinuxArm64,
    )
    .unwrap();
    Arc::make_mut(&mut function.contracts)
        .normalized_foreign_calls
        .push(build_normalized_foreign_call(
            1,
            foreign_operation,
            boundary_entry_plan,
            locator,
            "XGetImage",
            Vec::new(),
            target_vocabulary::TargetBoundaryResult::Scalar(
                target_vocabulary::TargetUnitScalarHomeRequirement {
                    defining_operation: foreign_operation,
                    source_value: return_value,
                    scalar_type: signed_i64(),
                    shape,
                },
            ),
        ));

    run_dce_without_store_forwarding(&mut function);

    assert!(
        !function.blocks[0]
            .instructions
            .iter()
            .any(|instruction| instruction.id == SelectedInstructionId(0)),
        "dead MaterializeI64 should be eliminated by DCE"
    );
    let normalization_copy = function.blocks[0]
        .instructions
        .iter()
        .find(|instruction| instruction.id == SelectedInstructionId(2))
        .expect("foreign-call scalar result normalization CopyI64 must survive");
    assert_eq!(
        normalization_copy.provenance.operations_slice(),
        vec![foreign_operation],
        "foreign-call result normalization CopyI64 must not absorb dead operation provenance"
    );
    assert!(
        !normalization_copy.provenance.has_any_obligations(),
        "foreign-call result normalization CopyI64 must not absorb dead obligations"
    );
    let terminator_provenance = &terminator_instruction(&function.blocks[0].terminator).provenance;
    assert!(
        terminator_provenance
            .operations_slice()
            .contains(&dead_operation),
        "dead operation provenance should fall back to the block terminator"
    );
    assert!(
        terminator_provenance
            .obligations_slice()
            .contains(&dead_obligation),
        "dead obligation should fall back to the block terminator"
    );
}
