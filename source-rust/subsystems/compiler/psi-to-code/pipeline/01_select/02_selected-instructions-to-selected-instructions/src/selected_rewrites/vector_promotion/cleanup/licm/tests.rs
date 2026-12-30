// Unit tests for LICM hoisting, pointer origin analysis, and dominator/liveness helpers.

use super::super::fixtures::*;
use super::*;
use selected_instructions::{
    SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts, SelectedInstruction,
    SelectedInstructionKind as Kind, SelectedInstructionProvenance, SelectedOperand,
    SelectedStructuralBinding, SelectedStructuralTransport, SelectedSuccessor,
};
use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, ObligationId, OperationId, PlaceId, StructuralTypeId, ValueId,
};
use std::sync::Arc;
use target_vocabulary::LegalizedStructuralContract;
use terminal_psi::StructuralAccess;

fn structural_contract(
    parameters: Vec<target_vocabulary::LegalizedCallUnitParameter>,
) -> Option<LegalizedStructuralContract> {
    Some(LegalizedStructuralContract {
        result: None,
        structural_types: vec![].into(),
        parameters: Arc::from(parameters),
        structural_places: Arc::from([]),
        entry_claims: Arc::from([]),
        block_entry_claims: Arc::from([]),
        published_service_ceiling: Arc::from([]),
    })
}

fn three_block_loop(
    fixture: &SelectedIrFixture,
    preheader_bindings: Vec<selected_instructions::SelectedValueBinding>,
    body: Vec<SelectedInstruction>,
    branch_id: u32,
    backedge_bindings: Vec<selected_instructions::SelectedValueBinding>,
    exit_structural_bindings: Vec<SelectedStructuralBinding>,
    return_id: u32,
) -> SelectedBlocks {
    SelectedBlocks::from(vec![
        block_from_raw_ids(
            0,
            1,
            Vec::new(),
            fixture.jump_with_bindings(1, 1, 2, 1, preheader_bindings),
        ),
        block_from_raw_ids(
            1,
            2,
            body,
            fixture.branch_nonzero(
                branch_id,
                successor_with_bindings(1, 2, 2, backedge_bindings),
                SelectedSuccessor {
                    structural_bindings: exit_structural_bindings,
                    ..successor_from_raw_ids(2, 3, 3)
                },
            ),
        ),
        block_from_raw_ids(2, 3, Vec::new(), fixture.return_unit(return_id, 4)),
    ])
}

fn structural_whole_binding(
    parameter_place: PlaceId,
    argument_place: PlaceId,
    access: StructuralAccess,
    argument_register: VirtualRegisterId,
    destination: LocalStorageSlotId,
) -> SelectedStructuralBinding {
    SelectedStructuralBinding {
        semantic: operation_operands::values::AbstractStructuralBinding {
            parameter: parameter_place,
            argument: terminal_psi::StructuralArgument::whole(argument_place, access),
        },
        transport: SelectedStructuralTransport::WholeValue {
            argument: argument_register,
            source_byte_offset: 0,
            destination,
            byte_size: 8,
            alignment: 8,
        },
        source_indices: Vec::new(),
    }
}

fn run_hoist(
    fixture: &SelectedIrFixture,
    function: &mut SelectedFunction,
    place_size: usize,
) -> bool {
    hoist_loop_invariants(
        function,
        &fixture.environment,
        fixture.vector_register_class(),
        |_| place_size,
        |_| false,
    )
}

#[test]
fn licm_checks_preheader_features_and_exact_ownership() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    let fixture = SelectedIrFixture::linux_x64();
    let available =
        |feature| AvailableFeatures::X86_64(X86FeatureSet::from_feature(feature).with_implied());
    let packed = Kind::PackedAddI16x16Reg.algebraic_properties();
    assert!(!preheader_supports(
        packed,
        available(X86TargetFeature::Avx)
    ));
    assert!(preheader_supports(
        packed,
        available(X86TargetFeature::Avx2)
    ));
    let word = Kind::PackedBroadcastGpr512 { lane_bytes: 2 }.algebraic_properties();
    assert!(!preheader_supports(
        word,
        available(X86TargetFeature::Avx512f)
    ));
    assert!(preheader_supports(
        word,
        available(X86TargetFeature::Avx512bw)
    ));

    let obligation = ObligationId::new(1).unwrap();
    let accepted_fact = facts
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]));
    let mut value = fixture.plain_row_instruction(
        1,
        Kind::ExactAddI64 {
            obligation,
            accepted_fact,
        },
        fixture.keys.add_i64,
        &[0, 1, 2],
    );
    let baseline = available(X86TargetFeature::Sse2);
    assert!(!can_move_pure_register(&value, baseline));
    value.provenance.push_obligation(obligation);
    assert!(can_move_pure_register(&value, baseline));
    value
        .provenance
        .push_obligation(ObligationId::new(2).unwrap());
    assert!(!can_move_pure_register(&value, baseline));
    value.provenance.set_obligations(vec![obligation]);
    value.kind = Kind::ExactShiftLeftI64 {
        obligation,
        accepted_fact,
    };
    assert!(!can_move_pure_register(&value, baseline));
    value.kind = Kind::ExactDivideI64 {
        obligation,
        accepted_fact,
    };
    assert!(!can_move_pure_register(&value, baseline));
}

#[test]
fn licm_hoists_narrow_scalar_loads_with_width_cse_and_refuses_mutable_store() {
    let fixture = SelectedIrFixture::linux_x64();
    let load64_key = fixture.keys.load64.unwrap();
    let load32_key = fixture.keys.load32.unwrap();
    let load16_key = fixture.keys.load16.unwrap();
    let load8_key = fixture.keys.load8.unwrap();
    let store_key = fixture.keys.store.unwrap();

    let place_ro = PlaceId::new(1).unwrap();
    let place_rw = PlaceId::new(2).unwrap();
    let type_id = StructuralTypeId::new(1).unwrap();

    let body = vec![
        // Load64 at offset 0 and Load32 at offset 0: distinct widths must NOT CSE together.
        fixture.plain_row_instruction(10, Kind::Load64 { byte_offset: 0 }, load64_key, &[0, 2]),
        fixture.plain_row_instruction(11, Kind::Load32 { byte_offset: 0 }, load32_key, &[0, 3]),
        // Duplicate Load32 at offset 8: second must CSE to first.
        fixture.plain_row_instruction(12, Kind::Load32 { byte_offset: 8 }, load32_key, &[0, 4]),
        fixture.plain_row_instruction(13, Kind::Load32 { byte_offset: 8 }, load32_key, &[0, 5]),
        fixture.plain_row_instruction(14, Kind::Load16 { byte_offset: 12 }, load16_key, &[0, 6]),
        fixture.plain_row_instruction(15, Kind::Load8 { byte_offset: 14 }, load8_key, &[0, 7]),
        // Negative twin: Load32 from MutableBorrow parameter must NOT hoist.
        fixture.plain_row_instruction(16, Kind::Load32 { byte_offset: 0 }, load32_key, &[1, 8]),
        fixture.plain_row_instruction(
            17,
            Kind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store_key,
            &[1, 5],
        ),
        fixture.plain_row_instruction(
            18,
            Kind::CompareI64Zero,
            fixture.keys.compare_i64_zero,
            &[5],
        ),
    ];

    let mut virtual_registers = vec![
        structural_parameter_register(
            VirtualRegisterId(0),
            fixture.gpr_class,
            signed_i64(),
            place_ro,
            0,
        ),
        structural_parameter_register(
            VirtualRegisterId(1),
            fixture.gpr_class,
            signed_i64(),
            place_rw,
            1,
        ),
    ];
    virtual_registers.extend(fixture.i64_registers(&[
        (2, scratch_origin(10, 1)),
        (3, scratch_origin(11, 1)),
        (4, scratch_origin(12, 1)),
        (5, scratch_origin(13, 1)),
        (6, scratch_origin(14, 1)),
        (7, scratch_origin(15, 1)),
        (8, scratch_origin(16, 1)),
    ]));

    let mut function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural: structural_contract(vec![
                legalized_structural_parameter(
                    place_ro,
                    0,
                    type_id,
                    StructuralAccess::SharedBorrow,
                ),
                legalized_structural_parameter(
                    place_rw,
                    1,
                    type_id,
                    StructuralAccess::MutableBorrow,
                ),
            ]),
            ..empty_contracts(MachineId::new(1).unwrap(), virtual_registers)
        }),
        entry_block: SelectedBlockId(0),
        blocks: three_block_loop(&fixture, vec![], body, 20, vec![], vec![], 30),
    };

    assert!(
        run_hoist(&fixture, &mut function, 0),
        "narrow scalar loads from SharedBorrow must hoist"
    );

    let is_scalar_load = |kind: &&Kind| {
        matches!(
            kind,
            Kind::Load64 { .. } | Kind::Load32 { .. } | Kind::Load16 { .. } | Kind::Load8 { .. }
        )
    };
    let preheader_loads: Vec<&Kind> = function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| &instruction.kind)
        .filter(is_scalar_load)
        .collect();
    assert_eq!(
        preheader_loads.len(),
        5,
        "expected 5 unique SharedBorrow loads (Load64@0, Load32@0, Load32@8, Load16@12, Load8@14) hoisted with duplicate Load32@8 CSE-deleted, got {preheader_loads:?}"
    );
    let remaining_loop_loads: Vec<&Kind> = function.blocks[1]
        .instructions
        .iter()
        .map(|instruction| &instruction.kind)
        .filter(is_scalar_load)
        .collect();
    assert_eq!(
        remaining_loop_loads,
        vec![&Kind::Load32 { byte_offset: 0 }],
        "only the MutableBorrow Load32 must remain in the loop body"
    );
    let compare = function.blocks[1]
        .instructions
        .iter()
        .find(|instruction| matches!(instruction.kind, Kind::CompareI64Zero))
        .unwrap();
    assert_eq!(
        compare.operands[0].virtual_register,
        VirtualRegisterId(4),
        "CSE must rewrite uses of duplicate Load32@8 to the hoisted Load32@8 register"
    );
}

#[test]
fn licm_hoists_ephemeral_gpr_for_vec_load_and_cses_duplicate_loads() {
    let fixture = SelectedIrFixture::linux_arm64();
    let vector_class = fixture.vector_register_class();
    let address_offset_key = fixture.keys.address_offset.unwrap();
    let packed_load_key = fixture.keys.packed_load_128.unwrap();
    let from_pair_key = fixture.keys.packed_from_gpr64_pair.unwrap();
    let packed_add_key = fixture.keys.packed_add_i16x8_reg.unwrap();

    let place_ro = PlaceId::new(1).unwrap();
    let type_id = StructuralTypeId::new(1).unwrap();

    let body = vec![
        fixture.plain_row_instruction(
            10,
            Kind::AddressOffset { byte_offset: 16 },
            address_offset_key,
            &[0, 1],
        ),
        fixture.plain_row_instruction(
            11,
            Kind::PackedLoad128 { byte_offset: 0 },
            packed_load_key,
            &[1, 2],
        ),
        fixture.plain_row_instruction(
            12,
            Kind::AddressOffset { byte_offset: 16 },
            address_offset_key,
            &[0, 3],
        ),
        fixture.plain_row_instruction(
            13,
            Kind::PackedLoad128 { byte_offset: 0 },
            packed_load_key,
            &[3, 4],
        ),
        fixture.plain_row_instruction(
            14,
            Kind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::signed(-1),
            },
            fixture.keys.materialize_i64,
            &[5],
        ),
        fixture.plain_row_instruction(15, Kind::PackedFromGpr64Pair, from_pair_key, &[5, 5, 6]),
        fixture.plain_row_instruction(16, Kind::PackedAddI16x8Reg, packed_add_key, &[4, 6, 7]),
    ];

    let vec_scratch = |id: u32, instruction: u32| {
        scratch_virtual_register(
            VirtualRegisterId(id),
            vector_class,
            unsigned_u128(),
            SelectedInstructionId(instruction),
            1,
        )
    };
    let virtual_registers = vec![
        structural_parameter_register(
            VirtualRegisterId(0),
            fixture.gpr_class,
            signed_i64(),
            place_ro,
            0,
        ),
        fixture.i64_register(1, scratch_origin(10, 1)),
        vec_scratch(2, 11),
        fixture.i64_register(3, scratch_origin(12, 1)),
        vec_scratch(4, 13),
        fixture.i64_register(5, scratch_origin(14, 1)),
        vec_scratch(6, 15),
        vec_scratch(7, 16),
    ];

    let mut function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural: structural_contract(vec![legalized_structural_parameter(
                place_ro,
                0,
                type_id,
                StructuralAccess::SharedBorrow,
            )]),
            ..empty_contracts(MachineId::new(1).unwrap(), virtual_registers)
        }),
        entry_block: SelectedBlockId(0),
        blocks: three_block_loop(&fixture, vec![], body, 20, vec![], vec![], 30),
    };

    let mut unproved = function.clone();
    assert!(run_hoist(&fixture, &mut unproved, 0));
    assert!(unproved.blocks[1].instructions.iter().any(|instruction| {
        instruction.kind == Kind::PackedAddI16x8Reg
            && instruction.operands[0].virtual_register == VirtualRegisterId(2)
    }));

    let machine = FunctionMachineContext::from_policies(
        &function,
        &fixture.environment,
        calling_conventions::CallingPolicy::native_for_target(fixture.environment.target()),
        target::TargetCpuFeaturePolicies::Aarch64 {
            guaranteed: target::Aarch64FeatureSet::BASELINE_AARCH64,
            disabled: target::Aarch64FeatureSet::EMPTY,
        },
        X86FeatureSet::EMPTY,
    );
    let hoist = |candidate: &mut SelectedFunction| {
        hoist_invariants_for_machine(
            &machine,
            candidate,
            &fixture.environment,
            vector_class,
            |_| 0,
            |_| false,
            LicmHoistOptions::default(),
        ) == HoistOutcome::Changed
    };
    let mut with_implicit_input = function.clone();
    let compare = fixture.row(fixture.keys.compare_i64_zero);
    assert!(!compare.implicit_defs.is_empty());
    with_implicit_input.blocks[1]
        .instructions
        .last_mut()
        .unwrap()
        .implicit_uses = compare.implicit_defs.as_slice().into();
    assert!(hoist(&mut with_implicit_input));
    assert!(
        with_implicit_input.blocks[1]
            .instructions
            .iter()
            .any(|instruction| instruction.kind == Kind::PackedAddI16x8Reg)
    );
    assert!(hoist(&mut function));
    let preheader_vector_loads = function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::PackedLoad128 { .. }))
        .count();
    assert_eq!(
        preheader_vector_loads, 1,
        "expected exactly 1 hoisted PackedLoad128 with duplicate CSE'd"
    );
    assert!(
        function.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::PackedFromGpr64Pair)),
        "expected ephemeral MaterializeI64 + PackedFromGpr64Pair to hoist"
    );
    let add = function.blocks[0]
        .instructions
        .iter()
        .find(|instruction| matches!(instruction.kind, Kind::PackedAddI16x8Reg))
        .expect("NEON proof in the preheader allows the invariant packed add to move");
    assert_eq!(
        add.operands[0].virtual_register,
        VirtualRegisterId(2),
        "duplicate PackedLoad128 must CSE to the hoisted vec_a register"
    );
}

#[test]
fn compute_dominators_if_cyclic_skips_dag_and_computes_euler_for_loops() {
    // Pure diamond DAG: 0 -> {1, 2}, 1 -> 3, 2 -> 3.
    let dag_successors = FlatBlockGraph {
        offsets: &[0, 2, 3, 4, 4],
        targets: &[1, 2, 3, 3],
    };
    let dag_predecessors = FlatBlockGraph {
        offsets: &[0, 0, 1, 2, 4],
        targets: &[0, 0, 1, 2],
    };
    assert!(compute_dominators_if_cyclic(4, 0, &dag_predecessors, &dag_successors).is_none());

    // Cyclic CFG: 0 -> 1, 1 -> {2, 3}, 2 -> 1; unreachable block 4 -> 1.
    let loop_successors = FlatBlockGraph {
        offsets: &[0, 1, 3, 4, 4, 5],
        targets: &[1, 2, 3, 1, 1],
    };
    let loop_predecessors = FlatBlockGraph {
        offsets: &[0, 0, 3, 4, 5, 5],
        targets: &[0, 2, 4, 1, 1],
    };
    let dominators = compute_dominators_if_cyclic(5, 0, &loop_predecessors, &loop_successors)
        .expect("cyclic CFG must compute dominators");
    assert!(dominators.dominates(0, 1));
    assert!(dominators.dominates(1, 2));
    assert!(dominators.dominates(1, 3));
    assert!(!dominators.dominates(2, 3));
    assert!(!dominators.dominates(1, 4));
    assert!(!dominators.dominates(4, 4));
}

#[test]
fn loop_pressure_liveness_worklist_handles_backedge_params_and_exit_live() {
    // Loop blocks [1, 2, 3] plus exit block [4] inside a 5-block function (0=preheader).
    // Edges: 0 -> 1, 1 -> {2, 4}, 2 -> {3, 1}, 3 -> 1.
    let successors = FlatBlockGraph {
        offsets: &[0, 1, 3, 5, 6, 6],
        targets: &[1, 2, 4, 3, 1, 1],
    };
    let ordered = [1usize, 2, 3, 4];
    let block_to_local = [usize::MAX, 0, 1, 2, 3];
    // Local 0 (block 1): exits to block 4, block param bit 0, defs bit 0|2.
    // Local 1 (block 2): uses bit 0|1, edge_out_uses bit 4.
    // Local 2 (block 3): uses bit 3, defs bit 1.
    // Local 3 (block 4, exit): uses bit 5 (0b100000).
    let block_params = [0b000001u64, 0, 0, 0];
    let edge_out_uses = [0u64, 0b010000, 0, 0];
    let use_sets = [0u64, 0b000011, 0b001000, 0b100000];
    let def_sets = [0b000101u64, 0, 0b000010, 0];
    let mut live_in = vec![0u64; 4];
    let mut live_out = vec![0u64; 4];
    solve_loop_pressure_liveness_worklist(
        4,
        1,
        LocalBlockGraph {
            ordered: &ordered,
            block_to_local: &block_to_local,
            succs: &successors,
        },
        LivenessBitsets {
            block_params: &block_params,
            edge_out_uses: &edge_out_uses,
            use_sets: &use_sets,
            def_sets: &def_sets,
        },
        &mut live_in,
        &mut live_out,
        &mut Default::default(),
    );
    // Local 3 (exit): out = 0, in = 0b100000.
    // Local 0: out = in[3] | in[1] = 0b111011, in = out & !0b101 = 0b111010.
    // Incoming across backedges into local 0 masks param bit 0 -> 0b111010.
    // Local 2: out = 0b111010, in = 0b001000 | (0b111010 & !0b10) = 0b111000.
    // Local 1: out = in[2] | 0b111010 | edge(0b010000) = 0b111010, in = 0b000011 | 0b111010 = 0b111011.
    assert_eq!(&live_out[..3], &[0b111011, 0b111010, 0b111010]);
    assert_eq!(&live_in[..3], &[0b111010, 0b111011, 0b111000]);
}

#[test]
fn loop_pressure_liveness_keeps_disjoint_exit_blocks_separate() {
    // Loop blocks [1, 2] with two disjoint exits: block 1 -> exit 3 (uses bit 0),
    // block 2 -> exit 4 (uses bit 1), block 2 -> backedge 1.
    let successors = FlatBlockGraph {
        offsets: &[0, 1, 3, 5, 5, 5],
        targets: &[1, 2, 3, 1, 4],
    };
    let ordered = [1usize, 2, 3, 4];
    let block_to_local = [usize::MAX, 0, 1, 2, 3];
    let block_params = [0u64; 4];
    let edge_out_uses = [0u64; 4];
    let use_sets = [0u64, 0, 0b01, 0b10];
    let def_sets = [0b01u64, 0b10, 0, 0];
    let mut live_in = vec![0u64; 4];
    let mut live_out = vec![0u64; 4];
    solve_loop_pressure_liveness_worklist(
        4,
        1,
        LocalBlockGraph {
            ordered: &ordered,
            block_to_local: &block_to_local,
            succs: &successors,
        },
        LivenessBitsets {
            block_params: &block_params,
            edge_out_uses: &edge_out_uses,
            use_sets: &use_sets,
            def_sets: &def_sets,
        },
        &mut live_in,
        &mut live_out,
        &mut Default::default(),
    );
    assert_eq!(live_out[0], 0b01, "block 1 exit must only carry bit 0");
    assert_eq!(live_out[1], 0b10, "block 2 exit must only carry bit 1");
    assert_eq!(
        live_in[0], 0,
        "neither exit-local bit should leak into loop entry"
    );
    assert_eq!(
        live_in[1], 0,
        "block 1's exit bit must not leak into block 2"
    );
}

#[test]
fn build_pointer_origins_and_analyze_loop_writes_cover_multidef_edges_and_call_terminators() {
    use selected_instructions::SelectedCallTarget;

    let fixture = SelectedIrFixture::linux_x64();
    let first_class = fixture
        .environment
        .physical()
        .model()
        .classes
        .first()
        .map(|class| class.id)
        .unwrap();
    let jump_key = fixture.keys.jump;
    let make_operand = |index: u16, register: u32, access: RegisterOperandAccess| {
        plain_register_operand(index, VirtualRegisterId(register), access, first_class)
    };
    let make_instruction = |id: u32, kind: Kind, operands: Vec<SelectedOperand>| {
        plain_instruction(SelectedInstructionId(id), kind, jump_key, operands.into())
    };

    let slot_a = LocalStorageSlotId::Boundary {
        operation: OperationId::new(1).unwrap(),
    };
    let slot_b = LocalStorageSlotId::Boundary {
        operation: OperationId::new(2).unwrap(),
    };
    let block_0 = SelectedBlockId(0);
    let source_block_0 = BlockId::new(1).unwrap();

    let make_function = |instructions: Vec<SelectedInstruction>, terminator: SelectedTerminator| {
        fixture.function_with_slots(
            vec![
                local_storage_slot(slot_a, 8, 8),
                local_storage_slot(slot_b, 8, 8),
            ],
            Vec::new(),
            Vec::new(),
            vec![selected_block(
                block_0,
                SelectedBlockOrigin::Source(source_block_0),
                instructions,
                terminator,
            )],
        )
    };

    // 1. Positive / negative twin for `build_pointer_origins` multi-def `FrameAddress`:
    //    `slot_a` uses single-def vreg 10 (tracked, non-escaping);
    //    `slot_b` uses multi-def vreg 11 (untracked -> must be marked escaped).
    let origins_function = make_function(
        vec![
            make_instruction(
                1,
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_a).into(),
                    byte_offset: 0,
                },
                vec![make_operand(0, 10, RegisterOperandAccess::Def)],
            ),
            make_instruction(
                2,
                Kind::Load64 { byte_offset: 0 },
                vec![
                    make_operand(0, 10, RegisterOperandAccess::Use),
                    make_operand(1, 12, RegisterOperandAccess::Def),
                ],
            ),
            make_instruction(
                3,
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_b).into(),
                    byte_offset: 0,
                },
                vec![make_operand(0, 11, RegisterOperandAccess::Def)],
            ),
        ],
        return_terminator(make_instruction(9, Kind::ReturnUnit, Vec::new()), 1),
    );
    let pointer_info = build_pointer_origins(&origins_function, |register| {
        register == VirtualRegisterId(11)
    });
    assert_eq!(
        pointer_info.origins.get(&VirtualRegisterId(10)),
        Some(&(LicmPtrRoot::Local(slot_a), 0))
    );
    assert!(!pointer_info.escaped_locals.contains(&slot_a));
    assert!(pointer_info.origins.get(&VirtualRegisterId(11)).is_none());
    assert!(
        pointer_info.escaped_locals.contains(&slot_b),
        "multi-def FrameAddress must mark its local slot escaped"
    );

    // 2. Positive / negative twins for `analyze_loop_writes`:
    let plain_successor = semantic_successor(block_0, source_block_0, None);
    let clean_function = make_function(
        Vec::new(),
        SelectedTerminator::Jump {
            instruction: make_instruction(10, Kind::Jump, Vec::new()),
            successor: plain_successor.clone(),
        },
    );
    let empty_origins = VregStampMap::new();
    let clean_summary = analyze_loop_writes(
        &clean_function,
        &[0],
        LoopPtrOrigins::base_only(&empty_origins),
    );
    assert!(!clean_summary.has_any_write);
    assert!(!clean_summary.has_unknown_write);
    assert!(!clean_summary.written_locals.contains(&slot_a));

    // Negative twin A: loop edge writes `slot_a` via `structural_bindings`.
    let mut writing_successor = plain_successor;
    writing_successor
        .structural_bindings
        .push(structural_whole_binding(
            PlaceId::new(1).unwrap(),
            PlaceId::new(2).unwrap(),
            StructuralAccess::Owned,
            VirtualRegisterId(1),
            slot_a,
        ));
    let edge_write_function = make_function(
        Vec::new(),
        SelectedTerminator::Jump {
            instruction: make_instruction(11, Kind::Jump, Vec::new()),
            successor: writing_successor,
        },
    );
    let edge_summary = analyze_loop_writes(
        &edge_write_function,
        &[0],
        LoopPtrOrigins::base_only(&empty_origins),
    );
    assert!(edge_summary.has_any_write);
    assert!(
        edge_summary.written_locals.contains(&slot_a),
        "structural_bindings destination local slot must be recorded as written"
    );

    // Negative twin B: loop block terminates in a call terminator (`TailCall`).
    let invoke_function = make_function(
        Vec::new(),
        SelectedTerminator::TailCall {
            instruction: make_instruction(
                12,
                Kind::TailCall {
                    target: SelectedCallTarget::Machine(MachineId::new(2).unwrap()),
                },
                Vec::new(),
            ),
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    );
    let invoke_summary = analyze_loop_writes(
        &invoke_function,
        &[0],
        LoopPtrOrigins::base_only(&empty_origins),
    );
    assert!(invoke_summary.has_any_write);
    assert!(
        invoke_summary.has_unknown_write,
        "call terminator inside loop must mark has_unknown_write"
    );

    // Scratch reuse: rostered local write on loop 0 must not leak into clean loop 1.
    let mut two_loops = make_function(
        vec![make_instruction(
            40,
            Kind::CopyI64,
            vec![
                make_operand(0, 1, RegisterOperandAccess::Use),
                make_operand(1, 2, RegisterOperandAccess::Def),
            ],
        )],
        SelectedTerminator::Jump {
            instruction: make_instruction(41, Kind::Jump, Vec::new()),
            successor: semantic_successor(block_0, source_block_0, None),
        },
    );
    let mut second_block = two_loops.blocks[0].clone();
    second_block.id = SelectedBlockId(1);
    second_block.instructions = vec![make_instruction(
        42,
        Kind::CopyI64,
        vec![
            make_operand(0, 1, RegisterOperandAccess::Use),
            make_operand(1, 3, RegisterOperandAccess::Def),
        ],
    )];
    two_loops.blocks = SelectedBlocks::from(vec![two_loops.blocks[0].clone(), second_block]);
    two_loops
        .memory_accesses
        .push(selected_instructions::SelectedMemoryAccess {
            instruction: SelectedInstructionId(40),
            origin: SelectedMemoryAccessOrigin::Block(source_block_0),
            place: PlaceId::new(10).unwrap(),
            role: SelectedMemoryAccessRole::WriteLocal { slot: slot_a },
            byte_offset: 0,
            byte_count: 8,
        });
    let mut scratch = LoopWriteScratch::new();
    let loop_0 = analyze_loop_writes_with_scratch(
        &two_loops,
        &[0],
        LoopPtrOrigins::base_only(&empty_origins),
        &mut scratch,
        false,
    );
    assert!(loop_0.has_any_write && loop_0.written_locals.contains(&slot_a));
    let loop_1 = analyze_loop_writes_with_scratch(
        &two_loops,
        &[1],
        LoopPtrOrigins::base_only(&empty_origins),
        &mut scratch,
        false,
    );
    assert!(
        !loop_1.has_any_write
            && !loop_1.written_locals.contains(&slot_a)
            && loop_1.written_places.is_empty()
    );
}

#[test]
fn hoist_loop_invariants_prunes_cse_memory_accesses_and_guards_settlements_and_spills() {
    let fixture = SelectedIrFixture::linux_x64();
    let load_key = fixture.keys.load64.expect("x86_64 load64");
    let place_ro = PlaceId::new(1).unwrap();
    let type_id = StructuralTypeId::new(1).unwrap();
    let ro_pointer = VirtualRegisterId(1);
    let loaded_a = VirtualRegisterId(2);
    let loaded_duplicate = VirtualRegisterId(3);

    let make_settlement = |block: SelectedBlockId, instruction_index: u32| {
        selected_instructions::SelectedBoundarySettlement {
            block,
            instruction_index,
            settlement:
                selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    edge: EdgeId::new(1).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                    ),
                    boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                },
        }
    };

    let make_function = |settled_block: Option<SelectedBlockId>, spill_duplicate: bool| {
        let body = vec![
            fixture.full_instruction(10, Kind::Load64 { byte_offset: 0 }, load_key, &[1, 2]),
            fixture.full_instruction(11, Kind::Load64 { byte_offset: 0 }, load_key, &[1, 3]),
            fixture.full_instruction(12, Kind::WrappingAddI64, fixture.keys.add_i64, &[2, 3, 4]),
        ];
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural: structural_contract(vec![legalized_structural_parameter(
                    place_ro,
                    0,
                    type_id,
                    StructuralAccess::SharedBorrow,
                )]),
                local_storage_slots: if spill_duplicate {
                    vec![local_storage_slot(
                        LocalStorageSlotId::Spill {
                            register: loaded_duplicate,
                        },
                        8,
                        8,
                    )]
                } else {
                    vec![]
                },
                memory_accesses: vec![
                    selected_instructions::SelectedMemoryAccess {
                        instruction: SelectedInstructionId(10),
                        origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
                        place: place_ro,
                        byte_offset: 0,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::ReadReturnedView {
                            producer: OperationId::new(1).unwrap(),
                        },
                    },
                    selected_instructions::SelectedMemoryAccess {
                        instruction: SelectedInstructionId(11),
                        origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
                        place: place_ro,
                        byte_offset: 0,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::ReadReturnedView {
                            producer: OperationId::new(2).unwrap(),
                        },
                    },
                ],
                boundary_settlements: settled_block
                    .into_iter()
                    .map(|block| make_settlement(block, 0))
                    .collect(),
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        structural_parameter_register(
                            ro_pointer,
                            fixture.gpr_class,
                            signed_i64(),
                            place_ro,
                            0,
                        ),
                        fixture.i64_register(2, scratch_origin(10, 1)),
                        fixture.i64_register(3, scratch_origin(11, 1)),
                        fixture.i64_register(4, scratch_origin(12, 1)),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: three_block_loop(&fixture, vec![], body, 20, vec![], vec![], 30),
        }
    };

    // Positive twin: first Load64 hoists and updates origin; duplicate Load64 is CSE-deleted
    // and its dangling SelectedMemoryAccess record is pruned.
    let mut plain = make_function(None, false);
    assert!(run_hoist(&fixture, &mut plain, 0));
    assert_eq!(plain.memory_accesses.len(), 1);
    assert_eq!(
        plain.memory_accesses[0].instruction,
        SelectedInstructionId(10)
    );
    assert_eq!(
        plain.memory_accesses[0].origin,
        SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap())
    );

    // A loop-body load now executes even on the zero-iteration path.
    // The same load in the header was already guaranteed to execute.
    let mut scratch = LicmScratch::default();
    for conditional in [true, false] {
        let mut function = make_function(None, false);
        if conditional {
            let body = std::mem::take(&mut function.blocks[1].instructions);
            function.blocks[1]
                .instructions
                .push(fixture.plain_row_instruction(
                    21,
                    Kind::CompareI64Zero,
                    fixture.keys.compare_i64_zero,
                    &[1],
                ));
            let SelectedTerminator::ConditionalBranch { when_nonzero, .. } =
                &mut function.blocks[1].terminator
            else {
                unreachable!()
            };
            *when_nonzero = successor_from_raw_ids(3, 4, 2);
            function
                .blocks
                .push(block_from_raw_ids(3, 4, body, fixture.jump(22, 1, 2, 5)));
            for access in &mut function.memory_accesses {
                access.origin = SelectedMemoryAccessOrigin::Block(BlockId::new(4).unwrap());
            }
        }
        let machine = FunctionMachineContext::baseline(&function, &fixture.environment);
        let outcome = hoist_invariants_for_machine(
            &machine,
            &mut function,
            &fixture.environment,
            fixture.vector_register_class(),
            |_| 0,
            |_| false,
            LicmHoistOptions {
                publication: None,
                scratch: Some(&mut scratch),
            },
        );
        assert!(outcome == HoistOutcome::Changed);
        assert_eq!(
            function.blocks[0].instructions[0].id,
            SelectedInstructionId(10)
        );
        assert_eq!(scratch.invalidated(loaded_a), conditional);
        assert!(!scratch.invalidated(ro_pointer));
    }

    // Negative twin A: settled preheader must not receive hoisted instructions.
    let mut settled_preheader = make_function(Some(SelectedBlockId(0)), false);
    assert!(!run_hoist(&fixture, &mut settled_preheader, 0));
    assert!(settled_preheader.blocks[0].instructions.is_empty());

    // Negative twin B: settled loop block must not lose hoisted instructions.
    let mut settled_loop = make_function(Some(SelectedBlockId(1)), false);
    assert!(!run_hoist(&fixture, &mut settled_loop, 0));
    assert_eq!(settled_loop.blocks[1].instructions.len(), 3);

    // Negative twin C: spill-referenced duplicate load destination must not be CSE-deleted.
    let mut spilled = make_function(None, true);
    assert!(run_hoist(&fixture, &mut spilled, 0));
    assert!(
        spilled
            .blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
            .any(|instruction| instruction.id == SelectedInstructionId(11)),
        "spill-referenced Load64(11) must remain defined rather than being CSE-deleted"
    );
    assert_eq!(spilled.memory_accesses.len(), 2);
}

#[test]
fn licm_guards_provenance_transfer_across_obligation_and_crash_barriers() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    let fixture = SelectedIrFixture::linux_x64();
    let make_function = |with_later_obligation_barrier: bool, unclaimed_work: bool| {
        let operation_id = OperationId::new(7).unwrap();
        let mut materialize = fixture.plain_row_instruction(
            10,
            Kind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(42),
            },
            fixture.keys.materialize_i64,
            &[0],
        );
        if !unclaimed_work {
            materialize.provenance.push_operation(operation_id);
        }
        materialize
            .provenance
            .push_work(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(operation_id),
                units: 1,
            });
        let mut compare = fixture.plain_row_instruction(
            11,
            Kind::CompareI64Zero,
            fixture.keys.compare_i64_zero,
            &[0],
        );
        if with_later_obligation_barrier {
            compare
                .provenance
                .push_obligation(ObligationId::new(1).unwrap());
        }
        SelectedFunction {
            contracts: Arc::new(empty_contracts(
                MachineId::new(1).unwrap(),
                vec![fixture.i64_register(0, scratch_origin(10, 0))],
            )),
            entry_block: SelectedBlockId(0),
            blocks: three_block_loop(
                &fixture,
                vec![],
                vec![materialize, compare],
                2,
                vec![],
                vec![],
                3,
            ),
        }
    };

    // Positive twin: clean work-bearing MaterializeI64 hoists and transfers work to terminator.
    let mut clean = make_function(false, false);
    assert!(run_hoist(&fixture, &mut clean, 0));
    assert_eq!(clean.blocks[0].instructions.len(), 1);
    let terminator_provenance = &terminator_instruction(&clean.blocks[1].terminator).provenance;
    assert!(terminator_provenance.work_settles_only_claimed_sites());
    assert_eq!(terminator_provenance.work_slice().len(), 1);

    // Negative twin 1: later obligation-bearing instruction blocks transferring work past it.
    let mut barred = make_function(true, false);
    assert!(!run_hoist(&fixture, &mut barred, 0));
    assert!(barred.blocks[0].instructions.is_empty());

    // Negative twin 2: unclaimed work settlement on instruction blocks hoisting.
    let mut unclaimed = make_function(false, true);
    assert!(!run_hoist(&fixture, &mut unclaimed, 0));
    assert!(unclaimed.blocks[0].instructions.is_empty());

    // Negative twin 3: later instruction carrying `inlined_obligations` blocks transferring
    // hoisted work to the terminator.
    let mut inlined_barred = make_function(false, false);
    inlined_barred.blocks[1].instructions[1]
        .provenance
        .push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(2).unwrap());
    assert!(!run_hoist(&fixture, &mut inlined_barred, 0));
    assert!(inlined_barred.blocks[0].instructions.is_empty());

    // Negative twin 4: later trapping instruction (`ExactRemainderI64`) blocks transferring
    // hoisted work to the terminator.
    let mut trap_barred = make_function(false, false);
    trap_barred.blocks[1].instructions.insert(
        1,
        fixture.plain_row_instruction(
            12,
            Kind::ExactRemainderI64 {
                obligation: ObligationId::new(3).unwrap(),
                accepted_fact: facts
                    .exact_facts
                    .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32])),
            },
            fixture.keys.add_i64,
            &[0, 0, 0],
        ),
    );
    assert!(!run_hoist(&fixture, &mut trap_barred, 0));
    assert!(trap_barred.blocks[0].instructions.is_empty());
}

#[test]
fn loop_scalar_promotion_guards_structural_exit_bindings_obligations_and_invariant_params() {
    let fixture = SelectedIrFixture::macos_arm64();
    let load64_key = fixture.keys.load64.unwrap();
    let store_key = fixture.keys.store.unwrap();

    let place_mutable = PlaceId::new(1).unwrap();
    let place_exit_parameter = PlaceId::new(2).unwrap();
    let type_struct = StructuralTypeId::new(1).unwrap();
    let destination_slot = structural_slot(1, 2);

    let build_function = |with_exit_structural_binding: bool,
                          with_store_obligation: bool,
                          via_header_parameter: bool| {
        let active_pointer = if via_header_parameter { 1 } else { 0 };
        let mut store_instruction = fixture.plain_row_instruction(
            12,
            Kind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store_key,
            &[active_pointer, 3],
        );
        if with_store_obligation {
            store_instruction
                .provenance
                .push_obligation(ObligationId::new(1).unwrap());
        }

        let preheader_bindings = if via_header_parameter {
            vec![register_value_binding_values(0, 1, 1, 2, unsigned_u64())]
        } else {
            vec![]
        };
        let backedge_bindings = if via_header_parameter {
            vec![register_value_binding_values(1, 2, 1, 2, unsigned_u64())]
        } else {
            vec![]
        };
        let exit_structural_bindings = if with_exit_structural_binding {
            vec![structural_whole_binding(
                place_exit_parameter,
                place_mutable,
                StructuralAccess::MutableBorrow,
                VirtualRegisterId(active_pointer),
                destination_slot,
            )]
        } else {
            vec![]
        };

        let mut virtual_registers = vec![
            structural_parameter_register(
                VirtualRegisterId(0),
                fixture.gpr_class,
                unsigned_u64(),
                place_mutable,
                0,
            ),
            fixture.u64_register(2, scratch_origin(10, 1)),
            fixture.u64_register(3, scratch_origin(11, 1)),
        ];
        if via_header_parameter {
            virtual_registers.push(fixture.u64_register(1, block_parameter_origin(1, 0, 2)));
        }

        let body = vec![
            fixture.plain_row_instruction(
                10,
                Kind::Load64 { byte_offset: 0 },
                load64_key,
                &[active_pointer, 2],
            ),
            fixture.plain_row_instruction(
                11,
                Kind::WrappingAddI64Immediate { offset: 1 },
                fixture.keys.add_i64_immediate,
                &[2, 3],
            ),
            store_instruction,
            fixture.plain_row_instruction(
                13,
                Kind::CompareI64Zero,
                fixture.keys.compare_i64_zero,
                &[3],
            ),
        ];

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                local_storage_slots: vec![local_storage_slot(destination_slot, 8, 8)],
                structural: structural_contract(vec![legalized_structural_parameter(
                    place_mutable,
                    0,
                    type_struct,
                    StructuralAccess::MutableBorrow,
                )]),
                ..empty_contracts(MachineId::new(1).unwrap(), virtual_registers)
            }),
            entry_block: SelectedBlockId(0),
            blocks: three_block_loop(
                &fixture,
                preheader_bindings,
                body,
                2,
                backedge_bindings,
                exit_structural_bindings,
                3,
            ),
        }
    };

    // Case 1: exit edge with structural binding MUST split into an EdgeTransfer block so
    // writeback stores execute BEFORE the structural binding rather than prepending to exit.
    let mut with_structural_binding = build_function(true, false, false);
    assert!(run_hoist(&fixture, &mut with_structural_binding, 8));
    assert_eq!(
        with_structural_binding.blocks.len(),
        4,
        "structural-binding exit edge must split into a writeback EdgeTransfer block"
    );
    assert!(
        with_structural_binding.blocks[2].instructions.is_empty(),
        "writeback store must not be prepended after the exit edge's structural binding"
    );
    assert!(
        with_structural_binding.blocks[3]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::Store { .. })),
        "split EdgeTransfer block must hold the writeback Store before forwarding structural_bindings"
    );
    let writeback_successor =
        &terminator_successors(&with_structural_binding.blocks[3].terminator)[0];
    assert_eq!(writeback_successor.structural_bindings.len(), 1);

    // Case 2: obligation-bearing Store must disqualify loop scalar promotion.
    let mut with_obligation = build_function(false, true, false);
    assert!(!run_hoist(&fixture, &mut with_obligation, 8));
    assert!(with_obligation.blocks[0].instructions.is_empty());

    // Case 3: invariant header BlockParameter carrying `@mutable` struct pointer propagates
    // into `loop_ptr_origins` and promotes cleanly.
    let mut via_parameter = build_function(false, false, true);
    assert!(run_hoist(&fixture, &mut via_parameter, 8));
    assert!(
        via_parameter.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::Load64 { byte_offset: 0 })),
        "invariant header parameter pointer must promote preheader Load64"
    );

    // Case 4: Store carrying `inlined_obligations` must disqualify loop scalar promotion.
    let mut with_inlined_obligation = build_function(false, false, false);
    let store_instruction = with_inlined_obligation.blocks[1]
        .instructions
        .iter_mut()
        .find(|instruction| matches!(instruction.kind, Kind::Store { .. }))
        .expect("loop body store");
    store_instruction
        .provenance
        .push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(4).unwrap());
    assert!(
        !run_hoist(&fixture, &mut with_inlined_obligation, 8),
        "Store carrying inlined_obligations must disqualify loop scalar promotion"
    );
    assert!(with_inlined_obligation.blocks[0].instructions.is_empty());

    // Case 5: Store carrying an obligation-bearing write role (`WriteByteSpan`)
    // must disqualify loop scalar promotion.
    let mut with_obligation_write = build_function(false, false, false);
    let store_id = with_obligation_write.blocks[1]
        .instructions
        .iter()
        .find(|instruction| matches!(instruction.kind, Kind::Store { .. }))
        .expect("loop body store")
        .id;
    Arc::make_mut(&mut with_obligation_write.contracts)
        .memory_accesses
        .push(selected_instructions::SelectedMemoryAccess {
            instruction: store_id,
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
            place: PlaceId::new(1).unwrap(),
            byte_offset: 0,
            byte_count: 8,
            role: SelectedMemoryAccessRole::WriteByteSpan {
                length: ValueId::new(1).unwrap(),
                obligation: ObligationId::new(5).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [2; 32],
                ),
            },
        });
    assert!(
        !run_hoist(&fixture, &mut with_obligation_write, 8),
        "Store with obligation write role must disqualify loop scalar promotion"
    );
    assert!(with_obligation_write.blocks[0].instructions.is_empty());

    // Case 6: `CopyBytes` touching a tracked local and an untracked pointer must disqualify
    // the promoted `@mutable` structural parameter rather than ignoring the second endpoint.
    let mut with_copy_bytes = build_function(false, false, false);
    let copy_bytes_key = fixture
        .keys
        .for_semantic(selected_instructions::MachineSemanticKind::CopyBytes)
        .unwrap();
    let local_slot = structural_slot(99, 99);
    let contracts_mut = Arc::make_mut(&mut with_copy_bytes.contracts);
    contracts_mut
        .local_storage_slots
        .push(local_storage_slot(local_slot, 8, 8));
    contracts_mut
        .virtual_registers
        .extend(fixture.u64_registers(&[
            (50, scratch_origin(80, 0)),
            (51, entry_origin(5, 99)),
            (52, scratch_origin(81, 0)),
        ]));
    with_copy_bytes.blocks[0]
        .instructions
        .push(fixture.plain_row_instruction(
            80,
            Kind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot).into(),
                byte_offset: 0,
            },
            fixture.keys.frame_address.unwrap(),
            &[50],
        ));
    with_copy_bytes.blocks[1]
        .instructions
        .push(fixture.plain_row_instruction(82, Kind::CopyBytes, copy_bytes_key, &[51, 50, 52]));
    assert!(
        !run_hoist(&fixture, &mut with_copy_bytes, 8),
        "CopyBytes with an untracked endpoint must disqualify structural parameter promotion"
    );

    // Case 6: critical exit edge targeting an existing `EdgeTransfer` block must NOT split
    // into an illegal `EdgeTransfer -> EdgeTransfer` chain.
    let mut with_edge_transfer_exit = build_function(true, false, false);
    with_edge_transfer_exit.blocks[2].origin = SelectedBlockOrigin::EdgeTransfer {
        edge: EdgeId::new(3).unwrap(),
        target: BlockId::new(3).unwrap(),
    };
    assert!(
        !run_hoist(&fixture, &mut with_edge_transfer_exit, 8),
        "critical exit edge targeting an EdgeTransfer block must refuse scalar promotion"
    );

    // Case 7: escaped `@mutable` structural parameter (derived via WrappingAddI64 with a
    // loop-variant offset and read through a sub-place memory_accesses row) must refuse
    // loop scalar promotion.
    let mut with_escaped_mutable = build_function(false, false, false);
    let contracts_mut = Arc::make_mut(&mut with_escaped_mutable.contracts);
    contracts_mut
        .virtual_registers
        .extend(fixture.u64_registers(&[(61, scratch_origin(60, 2)), (62, scratch_origin(61, 1))]));
    contracts_mut
        .memory_accesses
        .push(selected_instructions::SelectedMemoryAccess {
            instruction: SelectedInstructionId(61),
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
            place: PlaceId::new(777).unwrap(),
            byte_offset: 0,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        });
    with_escaped_mutable.blocks[1].instructions.insert(
        3,
        fixture.plain_row_instruction(60, Kind::WrappingAddI64, fixture.keys.add_i64, &[0, 3, 61]),
    );
    with_escaped_mutable.blocks[1].instructions.insert(
        4,
        fixture.plain_row_instruction(61, Kind::Load64 { byte_offset: 0 }, load64_key, &[61, 62]),
    );
    assert!(
        !run_hoist(&fixture, &mut with_escaped_mutable, 8),
        "escaped @mutable structural parameter must refuse loop scalar promotion"
    );

    // Case 8: loop-internal `structural_bindings` reading the promoted `@mutable` parameter
    // via `WholeValue` must disqualify promotion (no writeback runs on backedges).
    let mut with_internal_binding = build_function(false, false, false);
    if let SelectedTerminator::ConditionalBranch { when_nonzero, .. } =
        &mut with_internal_binding.blocks[1].terminator
    {
        when_nonzero
            .structural_bindings
            .push(structural_whole_binding(
                place_exit_parameter,
                place_mutable,
                StructuralAccess::MutableBorrow,
                VirtualRegisterId(0),
                destination_slot,
            ));
    }
    assert!(
        !run_hoist(&fixture, &mut with_internal_binding, 8),
        "loop-internal WholeValue structural binding reading promoted param must disqualify promotion"
    );

    // Case 9: `early_clobber` operand on the loop load must disqualify promotion.
    let mut with_early_clobber = build_function(false, false, false);
    with_early_clobber.blocks[1].instructions[0].operands[1].early_clobber = true;
    assert!(
        !run_hoist(&fixture, &mut with_early_clobber, 8),
        "early_clobber load operand must disqualify loop scalar promotion"
    );
}

#[test]
fn licm_deduplicates_identical_byte_literals_by_content_and_hoists_before_barrier_with_local_host()
{
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use target_vocabulary::{NativeByteLiteral, NativeFunctionPublication, NativePublicationFacts};

    let fixture = SelectedIrFixture::macos_arm64();
    let vector_class = fixture.vector_register_class();
    let image_address_key = fixture.keys.byte_literal_image_address.unwrap();
    let load128_key = fixture.keys.packed_load_128.unwrap();
    let add16_key = fixture.keys.packed_add_i16x8_reg.unwrap();

    let machine_id = MachineId::new(1).unwrap();
    let op_first = OperationId::new(10).unwrap();
    let op_second = OperationId::new(11).unwrap();
    let op_add = OperationId::new(12).unwrap();
    let op_barrier = OperationId::new(13).unwrap();
    let place_first = PlaceId::new(1).unwrap();
    let place_second = PlaceId::new(2).unwrap();

    let make_publication = |second_bytes: [u8; 16], first_align: u8, second_align: u8| {
        NativePublicationFacts::seal(
            vec![NativeFunctionPublication {
                machine: machine_id,
                operation_count: 2,
                sites: vec![
                    (PsiProvenance::Operation(op_first), 0),
                    (PsiProvenance::Operation(op_second), 1),
                ],
                byte_literals: vec![
                    NativeByteLiteral {
                        operation: op_first,
                        place: place_first,
                        alignment: first_align,
                        bytes: Arc::from(vec![76u8; 16]),
                    },
                    NativeByteLiteral {
                        operation: op_second,
                        place: place_second,
                        alignment: second_align,
                        bytes: Arc::from(second_bytes.to_vec()),
                    },
                ],
                call_targets: Vec::new(),
            }],
            Default::default(),
        )
        .unwrap()
    };

    let build_loop_function = || {
        let mut images = selected_instructions::SelectedPayloads::default();
        let mut first_address_provenance = SelectedInstructionProvenance::default();
        first_address_provenance.push_operation(op_first);
        first_address_provenance.push_work(WorkSettlement {
            site: PsiProvenance::Operation(op_first),
            units: 1,
        });
        let mut second_address_provenance = SelectedInstructionProvenance::default();
        second_address_provenance.push_operation(op_second);
        let mut add_provenance = SelectedInstructionProvenance::default();
        add_provenance.push_operation(op_add);
        let mut barrier_provenance = SelectedInstructionProvenance::default();
        barrier_provenance.push_operation(op_barrier);
        barrier_provenance.push_obligation(ObligationId::new(1).unwrap());

        let vec_scratch = |id: u32, instruction: u32, operand: u16| {
            scratch_virtual_register(
                VirtualRegisterId(id),
                vector_class,
                unsigned_u128(),
                SelectedInstructionId(instruction),
                operand,
            )
        };
        let virtual_registers = vec![
            fixture.i64_register(0, entry_origin(0, 1)),
            fixture.i64_register(1, scratch_origin(10, 0)),
            vec_scratch(2, 11, 1),
            fixture.i64_register(3, scratch_origin(12, 0)),
            vec_scratch(4, 13, 1),
            vec_scratch(5, 14, 2),
        ];

        let loop_instructions = vec![
            fixture.instruction_with_provenance(
                10,
                Kind::ImageAddress {
                    reference: images.push_image(SelectedImageAddressReference::ByteLiteral {
                        operation: op_first,
                        place: place_first,
                    }),
                },
                image_address_key,
                &[1],
                first_address_provenance,
            ),
            fixture.instruction(
                11,
                Kind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                &[1, 2],
            ),
            fixture.instruction_with_provenance(
                12,
                Kind::ImageAddress {
                    reference: images.push_image(SelectedImageAddressReference::ByteLiteral {
                        operation: op_second,
                        place: place_second,
                    }),
                },
                image_address_key,
                &[3],
                second_address_provenance,
            ),
            fixture.instruction(
                13,
                Kind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                &[3, 4],
            ),
            fixture.instruction_with_provenance(
                14,
                Kind::PackedAddI16x8Reg,
                add16_key,
                &[2, 4, 5],
                add_provenance,
            ),
            fixture.instruction_with_provenance(
                15,
                Kind::CompareI64Zero,
                fixture.keys.compare_i64_zero,
                &[0],
                barrier_provenance,
            ),
        ];

        SelectedFunction {
            contracts: Arc::new(selected_instructions::SelectedFunctionContracts {
                payloads: images,
                ..empty_contracts(machine_id, virtual_registers)
            }),
            entry_block: SelectedBlockId(0),
            blocks: three_block_loop(&fixture, vec![], loop_instructions, 2, vec![], vec![], 3),
        }
    };

    let run_with_publication = |publication: &NativePublicationFacts| {
        let mut function = build_loop_function();
        let machine = FunctionMachineContext::baseline(&function, &fixture.environment);
        let outcome = hoist_invariants_for_machine(
            &machine,
            &mut function,
            &fixture.environment,
            vector_class,
            |_| 0,
            |_| false,
            LicmHoistOptions {
                publication: Some(publication),
                scratch: None,
            },
        );
        (function, outcome)
    };

    // Positive: identical literal bytes CSE to one preheader ImageAddress + one PackedLoad128,
    // and pre-barrier work provenance transfers to the surviving PackedAddI16x8Reg host without
    // crossing the obligation-bearing CompareI64Zero barrier.
    let identical_publication = make_publication([76u8; 16], 2, 2);
    let (identical_function, outcome) = run_with_publication(&identical_publication);
    assert!(outcome == HoistOutcome::Changed);
    let preheader_image_count = identical_function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::ImageAddress { .. }))
        .count();
    let preheader_load_count = identical_function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::PackedLoad128 { .. }))
        .count();
    assert_eq!(
        preheader_image_count, 1,
        "identical literals must CSE to one preheader ImageAddress"
    );
    assert_eq!(
        preheader_load_count, 1,
        "identical literals must CSE to one preheader PackedLoad128"
    );
    assert!(
        identical_function.blocks[1]
            .instructions
            .iter()
            .all(|instruction| !matches!(
                instruction.kind,
                Kind::ImageAddress { .. } | Kind::PackedLoad128 { .. }
            )),
        "no ImageAddress or PackedLoad128 should remain inside the loop"
    );
    let host_add = identical_function.blocks[1]
        .instructions
        .iter()
        .find(|instruction| instruction.kind == Kind::PackedAddI16x8Reg)
        .expect("PackedAddI16x8Reg host must survive in loop");
    assert_eq!(
        host_add.operands[0].virtual_register, host_add.operands[1].virtual_register,
        "both uses should read the single CSE-hoisted vector register"
    );
    assert_eq!(host_add.provenance.work_slice().len(), 1);
    assert!(host_add.provenance.work_settles_only_claimed_sites());
    assert!(
        terminator_instruction(&identical_function.blocks[1].terminator)
            .provenance
            .work_slice()
            .is_empty(),
        "pre-barrier work provenance must not cross the obligation barrier onto the terminator"
    );

    // Negative control: distinct literal bytes must NOT CSE together (both hoist independently).
    let distinct_publication = make_publication([150u8; 16], 2, 2);
    let (distinct_function, distinct_outcome) = run_with_publication(&distinct_publication);
    assert!(distinct_outcome == HoistOutcome::Changed);
    let distinct_load_count = distinct_function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::PackedLoad128 { .. }))
        .count();
    assert_eq!(
        distinct_load_count, 2,
        "distinct literal bytes must hoist independently without CSE"
    );
}
