// Tests for loop-invariant code motion, slice-descriptor and `.rodata` load
// hoisting, pure integer ALU hoisting, register-pressure caps, loop scalar
// field promotion, and entry/edge def accounting across passes.

use super::super::fixtures::*;
use super::*;
use SelectedInstructionKind as Kind;
use operation_evidence::provenance::ValueDefinitionSite;
use selected_instructions::{
    SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, SelectedSuccessor,
    SelectedValueBinding,
};
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use target_vocabulary::{LegalizedCallUnitParameter, LegalizedStructuralContract};
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityIndex,
};

fn structural_contract(
    structural_types: Vec<StructuralTypeDeclaration>,
    parameters: Vec<LegalizedCallUnitParameter>,
) -> LegalizedStructuralContract {
    LegalizedStructuralContract {
        result: None,
        structural_types: structural_types.into(),
        parameters: parameters.into(),
        structural_places: std::sync::Arc::from([]),
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
    }
}

fn borrowed_view_type(
    type_id: StructuralTypeId,
    identity: u32,
    access: StructuralAccess,
) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: type_id,
        identity: TerminalIdentityIndex(identity),
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(access),
        }),
    }
}

fn block_memory_access(
    instruction: u32,
    block: u64,
    place: PlaceId,
    byte_offset: u32,
    byte_count: u32,
    role: SelectedMemoryAccessRole,
) -> SelectedMemoryAccess {
    SelectedMemoryAccess {
        instruction: SelectedInstructionId(instruction),
        origin: SelectedMemoryAccessOrigin::Block(BlockId::new(block).unwrap()),
        place,
        byte_offset,
        byte_count,
        role,
    }
}

fn four_block_loop(
    fixture: &SelectedIrFixture,
    virtual_registers: Vec<VirtualRegister>,
    body_instructions: Vec<SelectedInstruction>,
    backedge_jump_id: u32,
    exit_return_id: u32,
) -> SelectedFunction {
    fixture.function(
        virtual_registers,
        vec![
            block_from_raw_ids(0, 1, vec![], jump_to(1, fixture.keys.jump, 1, 2, 1)),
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
            block_from_raw_ids(
                2,
                3,
                body_instructions,
                jump_to(backedge_jump_id, fixture.keys.jump, 1, 2, 4),
            ),
            block_from_raw_ids(3, 4, vec![], fixture.return_unit(exit_return_id, 5)),
        ],
    )
}

fn run_hoist_with_policies(
    fixture: &SelectedIrFixture,
    function: &mut SelectedFunction,
    guaranteed: target::X86FeatureSet,
) {
    let policies = target::TargetCpuFeaturePolicies::X86_64 {
        guaranteed,
        disabled: target::X86FeatureSet::EMPTY,
    };
    super::licm::hoist_invariants_for_machine(
        &FunctionMachineContext::from_policies(
            function,
            &fixture.environment,
            calling_conventions::CallingPolicy::native_for_target(fixture.environment.target()),
            policies,
            target::X86FeatureSet::EMPTY,
        ),
        function,
        &fixture.environment,
        fixture.vector_register_class(),
        |_| 0,
        |_| false,
        super::licm::LicmHoistOptions::default(),
    );
}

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

#[test]
fn licm_hoists_packed_load128_from_shared_borrow_parameter_across_unrelated_stores() {
    let fixture = SelectedIrFixture::linux_arm64();
    let keys = &fixture.keys;
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let add_key = keys.packed_add_i16x8_reg.unwrap();
    let address_key = keys.address_offset.unwrap();
    let place_constants = PlaceId::new(1).unwrap();
    let place_destination = PlaceId::new(2).unwrap();
    let type_id = StructuralTypeId::new(1).unwrap();

    let virtual_registers = vec![
        structural_parameter_register(
            VirtualRegisterId(0),
            fixture.gpr_class,
            signed_i64(),
            place_constants,
            0,
        ),
        structural_parameter_register(
            VirtualRegisterId(1),
            fixture.gpr_class,
            signed_i64(),
            place_destination,
            1,
        ),
        fixture.i64_register(2, scratch_origin(10, 1)),
        fixture.vector_register(3, scratch_origin(11, 1)),
        fixture.vector_register(4, scratch_origin(12, 1)),
        fixture.vector_register(5, scratch_origin(13, 1)),
        fixture.vector_register(6, scratch_origin(14, 2)),
    ];
    let mut function = four_block_loop(
        &fixture,
        virtual_registers,
        vec![
            fixture.instruction(
                11,
                Kind::PackedLoad128 { byte_offset: 16 },
                load128_key,
                &[0, 3],
            ),
            fixture.instruction(
                10,
                Kind::AddressOffset { byte_offset: 80 },
                address_key,
                &[0, 2],
            ),
            fixture.instruction(
                12,
                Kind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                &[2, 4],
            ),
            fixture.instruction(
                13,
                Kind::PackedLoad128 { byte_offset: 16 },
                load128_key,
                &[0, 5],
            ),
            fixture.instruction(14, Kind::PackedAddI16x8Reg, add_key, &[5, 4, 6]),
            fixture.instruction(
                15,
                Kind::PackedStore128 { byte_offset: 0 },
                store128_key,
                &[1, 6],
            ),
        ],
        16,
        17,
    );
    Arc::make_mut(&mut function.contracts).structural = Some(structural_contract(
        vec![],
        vec![
            legalized_structural_parameter(
                place_constants,
                0,
                type_id,
                StructuralAccess::SharedBorrow,
            ),
            legalized_structural_parameter(
                place_destination,
                1,
                type_id,
                StructuralAccess::MutableBorrow,
            ),
        ],
    ));

    let changed = super::licm::hoist_loop_invariants(
        &mut function,
        &fixture.environment,
        fixture.vector_register_class(),
        |_| 0,
        |_| false,
    );
    assert!(changed);

    // Preheader must contain: PackedLoad128(k, 16) [11], AddressOffset(k, 80) [10], PackedLoad128(k80, 0) [12].
    // Duplicate PackedLoad128(k, 16) [13] must be CSE'd away.
    let preheader_ids: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.id)
        .collect();
    assert_eq!(
        preheader_ids,
        vec![
            SelectedInstructionId(11),
            SelectedInstructionId(10),
            SelectedInstructionId(12),
        ]
    );

    // Loop body must have ZERO PackedLoad128 left; only PackedAddI16x8Reg [14] and PackedStore128 [15].
    let body_ids: Vec<_> = function.blocks[2]
        .instructions
        .iter()
        .map(|instruction| instruction.id)
        .collect();
    assert_eq!(
        body_ids,
        vec![SelectedInstructionId(14), SelectedInstructionId(15)]
    );
    // And PackedAddI16x8Reg must now use `v_c1` (CSE'd from `v_c1_dup`).
    assert_eq!(
        function.blocks[2].instructions[0].operands[0].virtual_register,
        VirtualRegisterId(3)
    );
    assert_eq!(
        function.blocks[2].instructions[0].operands[1].virtual_register,
        VirtualRegisterId(4)
    );
}

#[test]
fn licm_hoists_packed_load128_from_non_escaping_local_slot_and_refuses_when_written() {
    use std::collections::HashMap;

    let fixture = SelectedIrFixture::linux_arm64();
    let keys = &fixture.keys;
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let slot = inlined_slot(0, 0);

    let build_function = |with_aliasing_local_store: bool| {
        let mut body_instructions = vec![
            fixture.instruction(
                10,
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot).into(),
                    byte_offset: 0,
                },
                keys.frame_address.unwrap(),
                &[1],
            ),
            fixture.instruction(
                11,
                Kind::PackedLoad128 { byte_offset: 16 },
                load128_key,
                &[1, 2],
            ),
            fixture.instruction(
                12,
                Kind::PackedStore128 { byte_offset: 0 },
                store128_key,
                &[0, 2],
            ),
        ];
        if with_aliasing_local_store {
            body_instructions.push(fixture.instruction(
                13,
                Kind::PackedStore128 { byte_offset: 16 },
                store128_key,
                &[1, 2],
            ));
        }
        let mut function = four_block_loop(
            &fixture,
            vec![
                fixture.i64_register(0, entry_origin(0, 1)),
                fixture.i64_register(1, scratch_origin(10, 0)),
                fixture.vector_register(2, scratch_origin(11, 1)),
            ],
            body_instructions,
            14,
            15,
        );
        Arc::make_mut(&mut function.contracts).local_storage_slots =
            vec![local_storage_slot(slot, 32, 16)];
        function
    };

    let slot_sizes: HashMap<_, _> = [(slot, 32_usize)].into_iter().collect();

    // Part A: read-only local slot -> both FrameAddress [10] and PackedLoad128 [11] hoist.
    let mut clean_function = build_function(false);
    super::licm::hoist_loop_invariants(
        &mut clean_function,
        &fixture.environment,
        fixture.vector_register_class(),
        |candidate_slot| slot_sizes.get(&candidate_slot).copied().unwrap_or(0),
        |_| false,
    );
    let preheader_clean: Vec<_> = clean_function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.id)
        .collect();
    assert_eq!(
        preheader_clean,
        vec![SelectedInstructionId(10), SelectedInstructionId(11)]
    );

    // Part B: aliasing store to local slot inside loop -> FrameAddress [10] hoists, PackedLoad128 [11] stays.
    let mut written_function = build_function(true);
    super::licm::hoist_loop_invariants(
        &mut written_function,
        &fixture.environment,
        fixture.vector_register_class(),
        |candidate_slot| slot_sizes.get(&candidate_slot).copied().unwrap_or(0),
        |_| false,
    );
    let preheader_written: Vec<_> = written_function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.id)
        .collect();
    assert_eq!(preheader_written, vec![SelectedInstructionId(10)]);
    assert!(
        written_function.blocks[2]
            .instructions
            .iter()
            .any(|instruction| instruction.id == SelectedInstructionId(11)),
        "PackedLoad128 must not be hoisted when the local slot is written in the loop"
    );
}

#[test]
fn licm_limits_packed_loads_by_access_calls_and_shared_vector_pressure() {
    use target::{
        X86FeatureSet,
        X86TargetFeature::{Avx2, Avx512bw, Avx512f, Sse2},
    };
    use terminal_psi::StructuralAccess::{MutableBorrow, SharedBorrow};

    let fixture = SelectedIrFixture::linux_x64();
    let keys = &fixture.keys;
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let add_key = keys.packed_add_i16x8_reg.unwrap();
    let vector_class = fixture.vector_register_class();
    let place_constants = PlaceId::new(1).unwrap();
    let place_destination = PlaceId::new(2).unwrap();
    let type_id = StructuralTypeId::new(1).unwrap();
    let make_parameter = |place: PlaceId, position: u32, access: StructuralAccess| {
        legalized_structural_parameter(place, position, type_id, access)
    };
    let wrap_loop = |virtual_registers: Vec<VirtualRegister>,
                     parameters: Vec<LegalizedCallUnitParameter>,
                     body_instructions: Vec<SelectedInstruction>| {
        let mut function = four_block_loop(&fixture, virtual_registers, body_instructions, 90, 91);
        Arc::make_mut(&mut function.contracts).structural =
            Some(structural_contract(vec![], parameters));
        function
    };
    let base_registers = vec![
        structural_parameter_register(
            VirtualRegisterId(0),
            fixture.gpr_class,
            signed_i64(),
            place_constants,
            0,
        ),
        structural_parameter_register(
            VirtualRegisterId(1),
            fixture.gpr_class,
            signed_i64(),
            place_destination,
            1,
        ),
        fixture.vector_register(2, scratch_origin(10, 1)),
    ];

    // Part A: MutableBorrow parameter + store in loop -> must NOT hoist.
    let mut mutable_function = wrap_loop(
        base_registers.clone(),
        vec![
            make_parameter(place_constants, 0, MutableBorrow),
            make_parameter(place_destination, 1, MutableBorrow),
        ],
        vec![
            fixture.instruction(
                10,
                Kind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                &[0, 2],
            ),
            fixture.instruction(
                11,
                Kind::PackedStore128 { byte_offset: 0 },
                store128_key,
                &[1, 2],
            ),
        ],
    );
    super::licm::hoist_loop_invariants(
        &mut mutable_function,
        &fixture.environment,
        vector_class,
        |_| 0,
        |_| false,
    );
    assert!(
        mutable_function.blocks[0].instructions.is_empty(),
        "MutableBorrow PackedLoad128 must not be hoisted across loop stores"
    );

    // The outer body is the inner preheader. The two reads straddle a
    // block boundary and a store. Only shared input may reuse the first read.
    let wide_key = keys.packed_load_256.unwrap();
    let zmm_key = keys.packed_load_512.unwrap();
    let broadcast64 = Kind::PackedBroadcastLoad64To256 { byte_offset: 0 };
    let broadcast128 = Kind::PackedBroadcastLoad128To256 { byte_offset: 0 };
    let broadcast_word = Kind::PackedBroadcastGpr512 { lane_bytes: 2 };
    for (kind, key, feature, access, expected) in [
        (broadcast64, wide_key, Avx2, SharedBorrow, 1),
        (broadcast64, wide_key, Sse2, SharedBorrow, 0),
        (broadcast128, wide_key, Avx2, SharedBorrow, 1),
        (broadcast128, wide_key, Avx2, MutableBorrow, 0),
        (
            Kind::PackedLoad256 { byte_offset: 0 },
            wide_key,
            Avx2,
            SharedBorrow,
            1,
        ),
        (
            Kind::PackedLoad512 { byte_offset: 0 },
            zmm_key,
            Avx512f,
            SharedBorrow,
            1,
        ),
        (
            Kind::PackedBroadcastGpr512 { lane_bytes: 4 },
            zmm_key,
            Avx512f,
            SharedBorrow,
            2,
        ),
        (broadcast_word, zmm_key, Avx512f, SharedBorrow, 0),
        (broadcast_word, zmm_key, Avx512bw, SharedBorrow, 2),
    ] {
        let mut registers = base_registers[..2].to_vec();
        registers.push(fixture.i64_register(2, scratch_origin(20, 1)));
        let offset = fixture.instruction(
            20,
            Kind::AddressOffset { byte_offset: 16 },
            keys.address_offset.unwrap(),
            &[0, 2],
        );
        let mut function = wrap_loop(
            vec![],
            vec![
                make_parameter(place_constants, 0, access),
                make_parameter(place_destination, 1, MutableBorrow),
            ],
            vec![],
        );
        function.blocks[2].terminator = jump_to(90, keys.jump, 4, 5, 4);
        function.blocks.push(block_from_raw_ids(
            4,
            5,
            vec![offset],
            fixture.branch_nonzero(
                21,
                successor_from_raw_ids(5, 6, 7),
                successor_from_raw_ids(1, 2, 8),
            ),
        ));
        function.blocks.push(block_from_raw_ids(
            5,
            6,
            vec![],
            jump_to(92, keys.jump, 4, 5, 9),
        ));
        for index in 0..2_u32 {
            let value_register = 3 + index;
            let instruction_id = 22 + 2 * index;
            let class = fixture.row(key).operands[1].class;
            let bit_width = if key == wide_key { 256 } else { 512 };
            registers.push(plain_virtual_register(
                VirtualRegisterId(value_register),
                class,
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bit_width).unwrap()),
                scratch_origin(instruction_id, 1),
            ));
            let block = &mut function.blocks[4 + index as usize];
            block.instructions.push(fixture.instruction(
                instruction_id,
                kind,
                key,
                &[2, value_register],
            ));
            let (store_kind, store_key) = if key == wide_key {
                (
                    Kind::PackedStore256 {
                        byte_offset: 32 * index,
                    },
                    keys.packed_store_256.unwrap(),
                )
            } else {
                (
                    Kind::PackedStore512 {
                        byte_offset: 64 * index,
                    },
                    keys.packed_store_512.unwrap(),
                )
            };
            let store_base = if access == MutableBorrow { 0 } else { 1 };
            block.instructions.push(fixture.instruction(
                instruction_id + 1,
                store_kind,
                store_key,
                &[store_base, value_register],
            ));
        }
        function.virtual_registers = registers;
        run_hoist_with_policies(
            &fixture,
            &mut function,
            X86FeatureSet::from_feature(feature).with_implied(),
        );
        let preheader = &function.blocks[0].instructions;
        assert_eq!(
            preheader.first().map(|instruction| instruction.id),
            Some(SelectedInstructionId(20))
        );
        assert_eq!(
            preheader
                .iter()
                .filter(|instruction| instruction.kind == kind)
                .count(),
            expected,
            "{kind:?} {access:?} {feature:?}"
        );
        assert!(function.blocks[2].instructions.is_empty());
        for index in 0..2 {
            let body = &function.blocks[4 + index].instructions;
            assert_eq!(body.len(), if expected == 0 { 2 } else { 1 });
            let source = body.last().unwrap().operands[1].virtual_register;
            assert_eq!(
                source,
                VirtualRegisterId(if expected == 1 { 3 } else { 3 + index as u32 })
            );
        }
    }

    // Two identical ZMM loads share one preheader definition only when
    // AVX-512F is already established there and the source cannot alias writes.
    for (access, guaranteed, expected) in [
        (SharedBorrow, true, 1),
        (SharedBorrow, false, 0),
        (MutableBorrow, true, 0),
    ] {
        let mut registers = base_registers[..2].to_vec();
        let mut instructions = Vec::new();
        let store512_key = keys.packed_store_512.unwrap();
        let zmm_class = fixture.row(zmm_key).operands[1].class;
        for index in 0..2_u32 {
            let value_register = 2 + index;
            let load_id = 10 + index * 2;
            registers.push(plain_virtual_register(
                VirtualRegisterId(value_register),
                zmm_class,
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 512).unwrap()),
                scratch_origin(load_id, 1),
            ));
            instructions.push(fixture.instruction(
                load_id,
                Kind::PackedLoad512 { byte_offset: 4 },
                zmm_key,
                &[0, value_register],
            ));
            instructions.push(fixture.instruction(
                load_id + 1,
                Kind::PackedStore512 {
                    byte_offset: 64 * index,
                },
                store512_key,
                &[1, value_register],
            ));
        }
        let mut function = wrap_loop(
            registers,
            vec![
                make_parameter(place_constants, 0, access),
                make_parameter(place_destination, 1, MutableBorrow),
            ],
            instructions,
        );
        run_hoist_with_policies(
            &fixture,
            &mut function,
            if guaranteed {
                X86FeatureSet::from_feature(Avx512f).with_implied()
            } else {
                X86FeatureSet::EMPTY
            },
        );
        assert_eq!(function.blocks[0].instructions.len(), expected);
        let body = &function.blocks[2].instructions;
        if expected == 1 {
            let load = &function.blocks[0].instructions[0];
            assert_eq!(load.kind, Kind::PackedLoad512 { byte_offset: 4 });
            assert_eq!(body.len(), 2);
            assert!(body.iter().all(|store| {
                store.constraint == store512_key
                    && store.operands[1].virtual_register == load.operands[1].virtual_register
            }));
        } else {
            assert_eq!(body.len(), 4);
        }
    }

    // The same byte offset can name both a 16-byte and a 32-byte load.
    // Keep both widths distinct. The same registers back XMM and YMM, so
    // six live values of each width leave no room after the four-register reserve.
    for (access, live_pairs, expected) in [
        (SharedBorrow, 0_u32, 2),
        (MutableBorrow, 0, 0),
        (SharedBorrow, 6, 0),
    ] {
        let mut registers = base_registers[..2].to_vec();
        let mut loads = Vec::new();
        let mut stores = Vec::new();
        for pair in 0..=live_pairs {
            let source = if pair < live_pairs { 1 } else { 0 };
            let byte_offset = 32 * pair;
            for (load_kind, load_key, store_kind, store_key, scalar_type) in [
                (
                    Kind::PackedLoad128 { byte_offset },
                    load128_key,
                    Kind::PackedStore128 { byte_offset },
                    store128_key,
                    super::packed_vector_scalar_type(),
                ),
                (
                    Kind::PackedLoad256 { byte_offset },
                    wide_key,
                    Kind::PackedStore256 { byte_offset },
                    keys.packed_store_256.unwrap(),
                    ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 256).expect("u256"),
                    ),
                ),
            ] {
                let value_register = registers.len() as u32;
                let load_id = 10 + value_register;
                let class = fixture.row(load_key).operands[1].class;
                registers.push(plain_virtual_register(
                    VirtualRegisterId(value_register),
                    class,
                    scalar_type,
                    scratch_origin(load_id, 1),
                ));
                loads.push(fixture.instruction(
                    load_id,
                    load_kind,
                    load_key,
                    &[source, value_register],
                ));
                stores.push(fixture.instruction(
                    40 + value_register,
                    store_kind,
                    store_key,
                    &[1, value_register],
                ));
            }
        }
        loads.extend(stores);
        let mut mixed = wrap_loop(
            registers,
            vec![
                make_parameter(place_constants, 0, access),
                make_parameter(place_destination, 1, MutableBorrow),
            ],
            loads,
        );
        if live_pairs == 6 {
            let foundation = X86FeatureSet::from_feature(Avx512f).with_implied();
            for (guaranteed, hoisted) in [
                (foundation, 0),
                (foundation.with(target::X86TargetFeature::Avx512vl), 2),
            ] {
                let mut guarded = mixed.clone();
                run_hoist_with_policies(&fixture, &mut guarded, guaranteed);
                assert_eq!(guarded.blocks[0].instructions.len(), hoisted);
            }
        }
        super::licm::hoist_loop_invariants(
            &mut mixed,
            &fixture.environment,
            vector_class,
            |_| 0,
            |_| false,
        );
        let preheader = &mixed.blocks[0].instructions;
        assert_eq!(
            preheader.len(),
            expected,
            "{access:?}, {live_pairs} live pairs"
        );
        if expected > 0 {
            assert_eq!(preheader[0].constraint, load128_key);
            assert_eq!(preheader[1].constraint, wide_key);
        }
    }

    // Part B: SharedBorrow parameter, but loop contains CallUnit -> must NOT hoist.
    let mut call_function = wrap_loop(
        base_registers.clone(),
        vec![
            make_parameter(place_constants, 0, SharedBorrow),
            make_parameter(place_destination, 1, MutableBorrow),
        ],
        vec![
            fixture.instruction(
                10,
                Kind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                &[0, 2],
            ),
            fixture.instruction(
                11,
                Kind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(2).unwrap(),
                    ),
                },
                keys.call_unit[0],
                &[],
            ),
        ],
    );
    super::licm::hoist_loop_invariants(
        &mut call_function,
        &fixture.environment,
        vector_class,
        |_| 0,
        |_| false,
    );
    assert!(
        call_function.blocks[0].instructions.is_empty(),
        "PackedLoad128 must not be hoisted out of a loop containing a call"
    );

    // Part C: Register-pressure cap on x86-64 (16 XMM regs):
    // 10 live working vectors from `dst_ptr` + 5 distinct SharedBorrow loads from `k_ptr`.
    // Reserve = 4 -> headroom <= 16 - 4 - 10 = 2, so at most 2 distinct loads hoist.
    let mut cap_registers = base_registers[..2].to_vec();
    let mut cap_body = Vec::new();
    let mut next_register = 2_u32;
    let mut next_instruction = 10_u32;

    // 10 working vectors loaded from MutableBorrow `dst_ptr` (cannot hoist) all live at once.
    let mut work_vectors = Vec::new();
    for work_vector_index in 0..10_u32 {
        let register = next_register;
        next_register += 1;
        let instruction_id = next_instruction;
        next_instruction += 1;
        cap_registers.push(fixture.vector_register(register, scratch_origin(instruction_id, 1)));
        cap_body.push(fixture.instruction(
            instruction_id,
            Kind::PackedLoad128 {
                byte_offset: work_vector_index * 16,
            },
            load128_key,
            &[1, register],
        ));
        work_vectors.push(register);
    }

    // 5 distinct SharedBorrow loads from `k_ptr`, each consumed immediately with one working vector.
    for work_vector_index in 0..5_u32 {
        let constant_register = next_register;
        next_register += 1;
        let load_id = next_instruction;
        next_instruction += 1;
        cap_registers.push(fixture.vector_register(constant_register, scratch_origin(load_id, 1)));
        cap_body.push(fixture.instruction(
            load_id,
            Kind::PackedLoad128 {
                byte_offset: work_vector_index * 16,
            },
            load128_key,
            &[0, constant_register],
        ));

        let sum_register = next_register;
        next_register += 1;
        let add_id = next_instruction;
        next_instruction += 1;
        cap_registers.push(fixture.vector_register(sum_register, scratch_origin(add_id, 2)));
        cap_body.push(fixture.instruction(
            add_id,
            Kind::PackedAddI16x8Reg,
            add_key,
            &[
                work_vectors[work_vector_index as usize],
                constant_register,
                sum_register,
            ],
        ));

        let store_id = next_instruction;
        next_instruction += 1;
        cap_body.push(fixture.instruction(
            store_id,
            Kind::PackedStore128 {
                byte_offset: work_vector_index * 16,
            },
            store128_key,
            &[1, sum_register],
        ));
    }
    // Keep the remaining 5 working vectors live past all 5 constant loads so peak_live >= 10.
    for (work_vector_index, &work_vector) in work_vectors.iter().enumerate().skip(5) {
        let store_id = next_instruction;
        next_instruction += 1;
        cap_body.push(fixture.instruction(
            store_id,
            Kind::PackedStore128 {
                byte_offset: (work_vector_index as u32) * 16,
            },
            store128_key,
            &[1, work_vector],
        ));
    }

    let mut capped_function = wrap_loop(
        cap_registers,
        vec![
            make_parameter(place_constants, 0, SharedBorrow),
            make_parameter(place_destination, 1, MutableBorrow),
        ],
        cap_body,
    );
    super::licm::hoist_loop_invariants(
        &mut capped_function,
        &fixture.environment,
        vector_class,
        |_| 0,
        |_| false,
    );
    let hoisted_count = capped_function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::PackedLoad128 { .. }))
        .count();
    assert!(
        (1..=2).contains(&hoisted_count),
        "expected pressure cap to hoist 1..=2 loads on x86-64 (16 XMM regs), got {hoisted_count}"
    );
}

#[test]
fn licm_hoists_slice_descriptor_base_pointers_and_dce_eliminates_dead_length_loads() {
    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let load64_key = keys.load64.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let place_source = PlaceId::new(1).unwrap();
    let place_destination = PlaceId::new(2).unwrap();
    let source_type = StructuralTypeId::new(1).unwrap();
    let destination_type = StructuralTypeId::new(2).unwrap();

    let virtual_registers = vec![
        structural_parameter_register(
            VirtualRegisterId(0),
            fixture.gpr_class,
            unsigned_u64(),
            place_source,
            0,
        ),
        structural_parameter_register(
            VirtualRegisterId(1),
            fixture.gpr_class,
            unsigned_u64(),
            place_destination,
            1,
        ),
        fixture.u64_register(2, entry_origin(2, 1)),
        fixture.u64_register(3, scratch_origin(10, 1)),
        fixture.u64_register(4, scratch_origin(11, 1)),
        fixture.u64_register(5, scratch_origin(12, 1)),
        fixture.u64_register(6, scratch_origin(13, 2)),
        fixture.u64_register(7, scratch_origin(14, 2)),
        fixture.vector_register(8, scratch_origin(15, 1)),
        fixture.vector_register(9, scratch_origin(16, 1)),
        fixture.u64_register(10, scratch_origin(17, 1)),
        fixture.u64_register(11, scratch_origin(18, 1)),
        fixture.u64_register(12, scratch_origin(19, 2)),
        fixture.u64_register(13, scratch_origin(20, 2)),
        fixture.u64_register(14, scratch_origin(22, 1)),
        fixture.u64_register(15, scratch_origin(23, 1)),
        fixture.u64_register(16, scratch_origin(24, 2)),
    ];
    let mut function = four_block_loop(
        &fixture,
        virtual_registers,
        vec![
            fixture.copy_i64(10, 0, 3),
            fixture.instruction(11, Kind::Load64 { byte_offset: 0 }, load64_key, &[3, 4]),
            fixture.instruction(12, Kind::Load64 { byte_offset: 0 }, load64_key, &[3, 5]),
            fixture.instruction(13, Kind::ByteViewAddress, keys.add_i64, &[4, 2, 6]),
            fixture.instruction(14, Kind::ByteViewAddress, keys.add_i64, &[5, 2, 7]),
            fixture.instruction(
                15,
                Kind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                &[6, 8],
            ),
            fixture.instruction(
                16,
                Kind::PackedLoad128 { byte_offset: 16 },
                load128_key,
                &[7, 9],
            ),
            fixture.instruction(17, Kind::Load64 { byte_offset: 0 }, load64_key, &[1, 10]),
            fixture.instruction(18, Kind::Load64 { byte_offset: 8 }, load64_key, &[1, 11]),
            fixture.instruction(
                19,
                Kind::WrappingSubtractI64,
                keys.subtract_i64,
                &[11, 2, 12],
            ),
            fixture.instruction(20, Kind::ByteViewAddress, keys.add_i64, &[10, 2, 13]),
            fixture.instruction(
                21,
                Kind::PackedStore128 { byte_offset: 0 },
                store128_key,
                &[13, 8],
            ),
            fixture.instruction(22, Kind::Load64 { byte_offset: 0 }, load64_key, &[1, 14]),
            fixture.instruction(23, Kind::Load64 { byte_offset: 8 }, load64_key, &[1, 15]),
            fixture.instruction(24, Kind::ByteViewAddress, keys.add_i64, &[14, 2, 16]),
            fixture.instruction(
                25,
                Kind::PackedStore128 { byte_offset: 16 },
                store128_key,
                &[16, 9],
            ),
        ],
        90,
        91,
    );
    let contracts = Arc::make_mut(&mut function.contracts);
    contracts.structural = Some(structural_contract(
        vec![
            borrowed_view_type(source_type, 1, StructuralAccess::SharedBorrow),
            borrowed_view_type(destination_type, 2, StructuralAccess::MutableBorrow),
        ],
        vec![
            legalized_structural_parameter(
                place_source,
                0,
                source_type,
                StructuralAccess::SharedBorrow,
            ),
            legalized_structural_parameter(
                place_destination,
                1,
                destination_type,
                StructuralAccess::MutableBorrow,
            ),
        ],
    ));
    contracts.memory_accesses = vec![
        block_memory_access(
            11,
            3,
            place_source,
            0,
            8,
            SelectedMemoryAccessRole::ReadPlace,
        ),
        block_memory_access(
            17,
            3,
            place_destination,
            0,
            8,
            SelectedMemoryAccessRole::ReadPlace,
        ),
        block_memory_access(
            21,
            3,
            place_destination,
            0,
            16,
            SelectedMemoryAccessRole::WriteBacking,
        ),
        block_memory_access(
            25,
            3,
            place_destination,
            16,
            16,
            SelectedMemoryAccessRole::WriteBacking,
        ),
    ];

    run_empty_dce(&mut function);
    let hoisted = super::licm::hoist_loop_invariants(
        &mut function,
        &fixture.environment,
        fixture.vector_register_class(),
        |_| 0,
        |_| false,
    );
    assert!(
        hoisted,
        "expected src.ptr and dst.ptr to hoist to preheader"
    );
    run_empty_dce(&mut function);

    let preheader_load64s = function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::Load64 { byte_offset: 0 }))
        .count();
    let loop_load64s = function.blocks[2]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::Load64 { .. }))
        .count();
    let any_length_load = function.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::Load64 { byte_offset: 8 }))
    });
    let any_dead_subtract = function.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::WrappingSubtractI64))
    });
    let preheader_byte_views = function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::ByteViewAddress))
        .count();
    let loop_byte_views = function.blocks[2]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::ByteViewAddress))
        .count();

    assert_eq!(
        preheader_load64s, 2,
        "expected exactly 2 hoisted Load64(0) in preheader (src.ptr + dst.ptr)"
    );
    assert_eq!(loop_load64s, 0, "expected 0 Load64 remaining in loop body");
    assert!(
        !any_length_load,
        "expected dead .len Load64(8) to be deleted"
    );
    assert!(
        !any_dead_subtract,
        "expected dead sub consuming .len to be deleted"
    );
    assert_eq!(
        preheader_byte_views, 2,
        "expected invariant ByteViewAddress pairs to hoist to preheader and CSE to 1 each"
    );
    assert_eq!(
        loop_byte_views, 0,
        "expected 0 invariant ByteViewAddress remaining in loop body"
    );
}

#[test]
fn licm_and_dce_refuse_mutable_non_view_and_written_descriptor_load64() {
    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let load64_key = keys.load64.unwrap();
    let place_mutable = PlaceId::new(1).unwrap();
    let place_view = PlaceId::new(2).unwrap();
    let non_view_type = StructuralTypeId::new(1).unwrap();
    let view_type = StructuralTypeId::new(2).unwrap();

    // Both Load64s must stay inside the loop:
    // - `mut_ptr` is a non-view MutableBorrow whose backing memory can be mutated.
    // - `view_ptr` is a view descriptor whose own place has a `WritePlace` inside the loop.
    let mut function = four_block_loop(
        &fixture,
        vec![
            structural_parameter_register(
                VirtualRegisterId(0),
                fixture.gpr_class,
                unsigned_u64(),
                place_mutable,
                0,
            ),
            structural_parameter_register(
                VirtualRegisterId(1),
                fixture.gpr_class,
                unsigned_u64(),
                place_view,
                1,
            ),
            fixture.u64_register(2, scratch_origin(10, 1)),
            fixture.u64_register(3, scratch_origin(11, 1)),
        ],
        vec![
            fixture.instruction(10, Kind::Load64 { byte_offset: 0 }, load64_key, &[0, 2]),
            fixture.instruction(11, Kind::Load64 { byte_offset: 0 }, load64_key, &[1, 3]),
            fixture.instruction(
                12,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[1, 3],
            ),
        ],
        90,
        91,
    );
    let contracts = Arc::make_mut(&mut function.contracts);
    contracts.structural = Some(structural_contract(
        vec![borrowed_view_type(
            view_type,
            1,
            StructuralAccess::MutableBorrow,
        )],
        vec![
            legalized_structural_parameter(
                place_mutable,
                0,
                non_view_type,
                StructuralAccess::MutableBorrow,
            ),
            legalized_structural_parameter(
                place_view,
                1,
                view_type,
                StructuralAccess::MutableBorrow,
            ),
        ],
    ));
    contracts.memory_accesses = vec![block_memory_access(
        12,
        3,
        place_view,
        0,
        8,
        SelectedMemoryAccessRole::WritePlace,
    )];

    run_empty_dce(&mut function);
    let hoisted = super::licm::hoist_loop_invariants(
        &mut function,
        &fixture.environment,
        fixture.vector_register_class(),
        |_| 0,
        |_| false,
    );
    assert!(
        !hoisted,
        "must not hoist Load64 from non-view MutableBorrow or written view descriptor"
    );
    let loop_load64s = function.blocks[2]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::Load64 { .. }))
        .count();
    assert_eq!(
        loop_load64s, 2,
        "both non-view MutableBorrow and written descriptor Load64 must stay in loop body"
    );
}

#[test]
fn licm_hoists_rodata_byte_literal_image_address_and_packed_load128_across_stores() {
    use selected_instructions::SelectedImageAddressReference;
    use semantic_vocabulary::OperationId;

    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let load128_key = keys.packed_load_128.unwrap();

        let mut images = selected_instructions::SelectedPayloads::default();
        let mut function = four_block_loop(
            &fixture,
            vec![
                fixture.i64_register(0, entry_origin(0, 1)),
                fixture.i64_register(1, scratch_origin(10, 0)),
                fixture.i64_register(2, scratch_origin(11, 1)),
                fixture.vector_register(3, scratch_origin(12, 1)),
                fixture.vector_register(4, scratch_origin(13, 1)),
                fixture.vector_register(5, scratch_origin(14, 2)),
            ],
            vec![
                fixture.instruction(
                    10,
                    Kind::ImageAddress {
                        reference: images.push_image(SelectedImageAddressReference::ByteLiteral {
                            operation: OperationId::new(1).unwrap(),
                            place: PlaceId::new(1).unwrap(),
                        }),
                    },
                    keys.byte_literal_image_address.unwrap(),
                    &[1],
                ),
                fixture.instruction(
                    11,
                    Kind::AddressOffset { byte_offset: 16 },
                    keys.address_offset.unwrap(),
                    &[1, 2],
                ),
                fixture.instruction(
                    12,
                    Kind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    &[1, 3],
                ),
                fixture.instruction(
                    13,
                    Kind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    &[2, 4],
                ),
                fixture.instruction(
                    14,
                    Kind::PackedAddI16x8Reg,
                    keys.packed_add_i16x8_reg.unwrap(),
                    &[3, 4, 5],
                ),
                fixture.instruction(
                    15,
                    Kind::PackedStore128 { byte_offset: 0 },
                    keys.packed_store_128.unwrap(),
                    &[0, 5],
                ),
            ],
            90,
            91,
        );
        std::sync::Arc::make_mut(&mut function.contracts).payloads = images;

        let hoisted = super::licm::hoist_loop_invariants(
            &mut function,
            &fixture.environment,
            fixture.vector_register_class(),
            |_| 0,
            |_| false,
        );
        assert!(
            hoisted,
            "expected .rodata ImageAddress + PackedLoad128 to be hoisted"
        );
        let loop_rodata_loads = function.blocks[2]
            .instructions
            .iter()
            .filter(|instruction| {
                matches!(
                    instruction.kind,
                    Kind::ImageAddress { .. } | Kind::PackedLoad128 { .. }
                )
            })
            .count();
        assert_eq!(
            loop_rodata_loads, 0,
            "all .rodata ImageAddress and PackedLoad128 instructions must be hoisted out of the loop"
        );
        let preheader_loads = function.blocks[0]
            .instructions
            .iter()
            .filter(|instruction| matches!(instruction.kind, Kind::PackedLoad128 { .. }))
            .count();
        assert_eq!(
            preheader_loads, 2,
            "both .rodata PackedLoad128 instructions must land in the preheader"
        );
    }
}

#[test]
fn licm_hoists_pure_integer_alu_on_arm64_and_x64() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use selected_instructions::SelectedInstructionProvenanceData;
    use semantic_vocabulary::ObligationId;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let vector_class = fixture.row(keys.packed_add_i16x8_reg.unwrap()).operands[2].class;
        let plain_op =
            |id: u32, kind: Kind, key: register_model::RegisterConstraintKey, regs: &[u32]| {
                let virtual_registers: Vec<VirtualRegisterId> =
                    regs.iter().copied().map(VirtualRegisterId).collect();
                plain_instruction(
                    SelectedInstructionId(id),
                    kind,
                    key,
                    plain_register_operands(fixture.row(key), &virtual_registers),
                )
            };
        let plain_op_with_obligation =
            |id: u32,
             kind: Kind,
             key: register_model::RegisterConstraintKey,
             regs: &[u32],
             obligation: ObligationId| {
                let mut instruction = plain_op(id, kind, key, regs);
                instruction.provenance =
                    SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                        obligations: vec![obligation],
                        ..Default::default()
                    });
                instruction
            };

        // Entry-live invariant inputs: stride (v0), row_base (v1), x (v2).
        // Inside loop body (block 2):
        //   v3 = stride << 1, v4 = 3, v5 = stride * v4, v6 = row_base + x,
        //   v7 = v6 + v3, v8 = v7 + v5
        let multiply_obligation = ObligationId::new(11).unwrap();
        let add_obligation = ObligationId::new(12).unwrap();
        let accepted_fact = facts
            .exact_facts
            .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32]));
        let virtual_registers: Vec<VirtualRegister> = (0..9_u32)
            .map(|register_id| {
                fixture.i64_register(
                    register_id,
                    if register_id < 3 {
                        entry_origin(register_id as usize, u64::from(register_id) + 1)
                    } else {
                        result_origin(register_id + 7, u64::from(register_id) + 1)
                    },
                )
            })
            .collect();

        let body_instructions = vec![
            plain_op(
                10,
                Kind::ShiftLeftI64Immediate { shift: 1 },
                keys.extend_integer_word,
                &[0, 3],
            ),
            plain_op(
                11,
                Kind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::signed(3),
                },
                keys.materialize_i64,
                &[4],
            ),
            plain_op_with_obligation(
                12,
                Kind::ExactMultiplyI64 {
                    obligation: multiply_obligation,
                    accepted_fact,
                },
                keys.multiply_i64,
                &[0, 4, 5],
                multiply_obligation,
            ),
            plain_op_with_obligation(
                13,
                Kind::ExactAddI64 {
                    obligation: add_obligation,
                    accepted_fact,
                },
                keys.add_i64,
                &[1, 2, 6],
                add_obligation,
            ),
            plain_op(14, Kind::WrappingAddI64, keys.add_i64, &[6, 3, 7]),
            plain_op(15, Kind::WrappingAddI64, keys.add_i64, &[7, 5, 8]),
        ];
        let mut function = fixture.function(
            virtual_registers,
            vec![
                block_from_raw_ids(0, 1, vec![], jump_to(1, keys.jump, 1, 2, 1)),
                block_from_raw_ids(
                    1,
                    2,
                    vec![plain_op(
                        2,
                        Kind::CompareI64Zero,
                        keys.compare_i64_zero,
                        &[0],
                    )],
                    SelectedTerminator::ConditionalBranch {
                        instruction: instruction_without_operands(
                            SelectedInstructionId(3),
                            Kind::ConditionalBranchNonZero,
                            keys.conditional_branch,
                        ),
                        when_nonzero: successor_from_raw_ids(2, 3, 2),
                        when_zero: successor_from_raw_ids(3, 4, 3),
                    },
                ),
                block_from_raw_ids(2, 3, body_instructions, jump_to(90, keys.jump, 1, 2, 4)),
                block_from_raw_ids(3, 4, vec![], fixture.return_unit(91, 5)),
            ],
        );

        if target == NativeTarget::linux_x64() {
            // Model the real flag clobber of a shift, followed by a compare
            // which either replaces those flags or needs their prior value.
            let compare_row = fixture.row(keys.compare_i64_zero);
            let mut header_shift = function.clone();
            let mut shift = header_shift.blocks[2].instructions.remove(0);
            assert!(!compare_row.implicit_defs.is_empty());
            shift.clobbers = compare_row.implicit_defs.as_slice().into();
            let header = &mut header_shift.blocks[1].instructions;
            header[0].implicit_defs = compare_row.implicit_defs.as_slice().into();
            header.insert(0, shift);
            let mut live_flags = header_shift.clone();
            live_flags.blocks[1].instructions[1].implicit_uses =
                compare_row.implicit_defs.as_slice().into();

            assert!(!super::licm::hoist_scalar_bits(
                &mut live_flags,
                &fixture.environment,
                |_| false,
                None
            ));
            let mut without_compare = header_shift.clone();
            without_compare.blocks[1].instructions[1]
                .implicit_defs
                .clear();
            assert!(!super::licm::hoist_scalar_bits(
                &mut without_compare,
                &fixture.environment,
                |_| false,
                None
            ));
            assert!(super::licm::hoist_scalar_bits(
                &mut header_shift,
                &fixture.environment,
                |_| false,
                None
            ));
            assert_eq!(header_shift.blocks[0].instructions.len(), 1);
            assert_eq!(
                header_shift.blocks[0].instructions[0].id,
                SelectedInstructionId(10)
            );
        }

        let hoisted = super::licm::hoist_loop_invariants(
            &mut function,
            &fixture.environment,
            vector_class,
            |_| 0,
            |_| false,
        );
        assert!(
            hoisted,
            "{target:?}: expected pure integer ALU ops to hoist"
        );

        let preheader_kinds: Vec<&Kind> = function.blocks[0]
            .instructions
            .iter()
            .map(|instruction| &instruction.kind)
            .collect();
        assert!(
            preheader_kinds
                .iter()
                .any(|kind| matches!(kind, Kind::ShiftLeftI64Immediate { shift: 1 })),
            "{target:?}: expected stride*2 ShiftLeftI64Immediate in preheader, got {preheader_kinds:?}"
        );
        assert!(
            preheader_kinds
                .iter()
                .any(|kind| matches!(kind, Kind::ExactMultiplyI64 { .. })),
            "{target:?}: expected stride*3 ExactMultiplyI64 in preheader, got {preheader_kinds:?}"
        );
        assert!(
            preheader_kinds
                .iter()
                .any(|kind| matches!(kind, Kind::ExactAddI64 { .. })),
            "{target:?}: expected row_base+x ExactAddI64 in preheader, got {preheader_kinds:?}"
        );
        if target == NativeTarget::macos_arm64() {
            assert!(
                function.blocks[2].instructions.is_empty(),
                "{target:?}: expected all invariant pure ALU ops hoisted out of loop body, remaining: {:?}",
                function.blocks[2].instructions
            );
        }

        // Discharged obligations from hoisted Exact* ops must remain accounted for on block 2's terminator.
        let terminator_obligations = &terminator_instruction(&function.blocks[2].terminator)
            .provenance
            .obligations_slice();
        assert!(
            terminator_obligations.contains(&multiply_obligation)
                && terminator_obligations.contains(&add_obligation),
            "{target:?}: expected hoisted Exact* obligations preserved on source block terminator, got {terminator_obligations:?}"
        );
    }
}

#[test]
fn licm_refuses_hoisting_local_escaped_via_cfg_edge_argument() {
    let fixture = SelectedIrFixture::linux_arm64();
    let keys = &fixture.keys;
    let local_slot = inlined_slot(0, 0);

    let mut function = fixture.function(
        vec![
            fixture.i64_register(0, scratch_origin(10, 0)),
            fixture.i64_register(1, block_parameter_origin(1, 0, 2)),
            fixture.vector_register(2, entry_origin(0, 1)),
            fixture.i64_register(3, scratch_origin(12, 1)),
        ],
        vec![
            // Block 0 (preheader): ptr_x = FrameAddress(Local(0)); jump header(phi_ptr = ptr_x)
            block_from_raw_ids(
                0,
                1,
                vec![fixture.instruction(
                    10,
                    Kind::FrameAddress {
                        slot: FrameStorageSlotId::Local(local_slot).into(),
                        byte_offset: 0,
                    },
                    keys.frame_address.unwrap(),
                    &[0],
                )],
                SelectedTerminator::Jump {
                    instruction: instruction_without_operands(
                        SelectedInstructionId(1),
                        Kind::Jump,
                        keys.jump,
                    ),
                    successor: successor_with_bindings(
                        1,
                        2,
                        1,
                        vec![register_value_binding_values(0, 1, 1, 2, signed_i64())],
                    ),
                },
            ),
            // Block 1 (header)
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
            // Block 2 (body): PackedStore128(phi_ptr, val_vec); Load64(ptr_x, 0) -> loaded
            block_from_raw_ids(
                2,
                3,
                vec![
                    fixture.instruction(
                        11,
                        Kind::PackedStore128 { byte_offset: 0 },
                        keys.packed_store_128.unwrap(),
                        &[1, 2],
                    ),
                    fixture.instruction(
                        12,
                        Kind::Load64 { byte_offset: 0 },
                        keys.load64.unwrap(),
                        &[0, 3],
                    ),
                ],
                SelectedTerminator::Jump {
                    instruction: instruction_without_operands(
                        SelectedInstructionId(3),
                        Kind::Jump,
                        keys.jump,
                    ),
                    successor: successor_with_bindings(
                        1,
                        2,
                        4,
                        vec![register_value_binding_values(1, 2, 1, 2, signed_i64())],
                    ),
                },
            ),
            // Block 3 (exit)
            block_from_raw_ids(3, 4, vec![], fixture.return_unit(4, 5)),
        ],
    );
    // Roster the indirect store via `phi_ptr` as `WritePlace` (not `WriteLocal`),
    // so only CFG edge-argument escape tracking protects `local_slot` from hoisting.
    Arc::make_mut(&mut function.contracts).memory_accesses = vec![block_memory_access(
        11,
        3,
        PlaceId::new(7).unwrap(),
        0,
        16,
        SelectedMemoryAccessRole::WritePlace,
    )];

    let hoisted = super::licm::hoist_loop_invariants(
        &mut function,
        &fixture.environment,
        fixture.vector_register_class(),
        |_| 16,
        |_| false,
    );
    assert!(
        !hoisted,
        "local slot escaped through a CFG edge argument must not have its load hoisted past a store"
    );
    assert!(
        function.blocks[2]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::Load64 { .. })),
        "Load64 from escaped local slot must stay inside the loop body"
    );
}

#[test]
fn licm_refuses_hoisting_shared_borrow_across_unrostered_external_write() {
    let fixture = SelectedIrFixture::linux_arm64();
    let keys = &fixture.keys;
    let place_constants = PlaceId::new(1).unwrap();
    let type_id = StructuralTypeId::new(1).unwrap();

    let mut function = four_block_loop(
        &fixture,
        vec![
            structural_parameter_register(
                VirtualRegisterId(0),
                fixture.gpr_class,
                signed_i64(),
                place_constants,
                0,
            ),
            fixture.i64_register(1, entry_origin(1, 1)),
            fixture.vector_register(2, entry_origin(2, 2)),
            fixture.vector_register(3, scratch_origin(11, 1)),
        ],
        // Loop body: unrostered PackedStore128(ext_ptr, val_vec) + PackedLoad128(k_ptr) -> v_loaded
        vec![
            fixture.instruction(
                10,
                Kind::PackedStore128 { byte_offset: 0 },
                keys.packed_store_128.unwrap(),
                &[1, 2],
            ),
            fixture.instruction(
                11,
                Kind::PackedLoad128 { byte_offset: 0 },
                keys.packed_load_128.unwrap(),
                &[0, 3],
            ),
        ],
        3,
        4,
    );
    Arc::make_mut(&mut function.contracts).structural = Some(structural_contract(
        vec![],
        vec![legalized_structural_parameter(
            place_constants,
            0,
            type_id,
            StructuralAccess::SharedBorrow,
        )],
    ));

    let hoisted = super::licm::hoist_loop_invariants(
        &mut function,
        &fixture.environment,
        fixture.vector_register_class(),
        |_| 0,
        |_| false,
    );
    assert!(
        !hoisted,
        "unrostered PackedStore128 through an External pointer must block hoisting SharedBorrow loads"
    );
    assert!(
        function.blocks[2]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::PackedLoad128 { .. })),
        "PackedLoad128 must stay inside the loop body across an unrostered external write"
    );
}

#[test]
fn def_accounting_guards_entry_and_edge_parameters_across_passes() {
    use selected_instructions::{
        SelectedCaseDispatchSource, SelectedCasePayloadBinding, SelectedCasePayloadTransport,
        SelectedStructuralCaseEdge,
    };
    use semantic_vocabulary::{ClosedScalarType, StructuralCaseId, StructuralFieldId};
    use target_vocabulary::{LegalizedStructuralCasePayload, LegalizedValueDefinition};

    let fixture = SelectedIrFixture::linux_arm64();
    let keys = &fixture.keys;
    let vector_class = fixture.vector_register_class();
    let fixed_gpr = fixture
        .environment
        .physical()
        .model()
        .class(fixture.gpr_class)
        .unwrap()
        .views[0];
    let make_jump = |id: u32,
                     target_block: u32,
                     source_target: u64,
                     edge: u64,
                     bindings: Vec<SelectedValueBinding>,
                     structural_case: Option<SelectedStructuralCaseEdge>| {
        SelectedTerminator::Jump {
            instruction: instruction_without_operands(
                SelectedInstructionId(id),
                Kind::Jump,
                keys.jump,
            ),
            successor: SelectedSuccessor {
                structural_case,
                ..successor_with_bindings(target_block, source_target, edge, bindings)
            },
        }
    };
    let make_case_edge =
        |pointer: u32, transport: SelectedCasePayloadTransport| SelectedStructuralCaseEdge {
            source: SelectedCaseDispatchSource::Borrowed {
                place: PlaceId::new(1).unwrap(),
                pointer: VirtualRegisterId(pointer),
                byte_size: 8,
            },
            case: StructuralCaseId::new(1).unwrap(),
            case_tag: 0,
            payloads: vec![SelectedCasePayloadBinding {
                semantic: LegalizedStructuralCasePayload {
                    field: StructuralFieldId::new(1).unwrap(),
                    field_byte_offset: 0,
                    parameter: LegalizedValueDefinition {
                        value: ValueId::new(3).unwrap(),
                        scalar_type: ClosedScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                        definition_site: ValueDefinitionSite::BlockParameter {
                            block: BlockId::new(2).unwrap(),
                            position: 0,
                        },
                    },
                },
                transport,
            }],
            cleanup_actions: vec![],
        };

    // 1. `collect_multi_def_vregs`: ActivationOwner, entry_fixed_view, and CaseParameter
    //    redefined by instructions must be multi-def; a pure multi-predecessor BlockParameter
    //    must remain single-def.
    {
        let mut fixed_register = fixture.i64_register(1, scratch_origin(11, 0));
        fixed_register.entry_fixed_view = Some(fixed_gpr);
        let phi_binding = register_value_binding_values(4, 1, 3, 2, signed_i64());
        let case_edge = make_case_edge(
            4,
            SelectedCasePayloadTransport::Registers {
                argument: VirtualRegisterId(4),
                parameter: VirtualRegisterId(2),
            },
        );
        let function = fixture.function(
            vec![
                fixture.i64_register(0, VirtualRegisterOrigin::ActivationOwner),
                fixed_register,
                fixture.i64_register(2, scratch_origin(12, 0)),
                fixture.i64_register(3, block_parameter_origin(1, 0, 2)),
                fixture.i64_register(4, entry_origin(0, 1)),
            ],
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![
                        fixture.materialize_u64(10, 1, 0),
                        fixture.materialize_u64(11, 2, 1),
                        fixture.materialize_u64(12, 3, 2),
                    ],
                    make_jump(1, 1, 2, 1, vec![phi_binding.clone()], Some(case_edge)),
                ),
                block_from_raw_ids(1, 2, vec![], make_jump(2, 1, 2, 2, vec![phi_binding], None)),
            ],
        );
        let multi_def = super::slot_analysis::collect_multi_def_vregs(&function);
        assert!(
            multi_def.contains(&VirtualRegisterId(0)),
            "redefined ActivationOwner must be multi-def"
        );
        assert!(
            multi_def.contains(&VirtualRegisterId(1)),
            "redefined entry_fixed_view must be multi-def"
        );
        assert!(
            multi_def.contains(&VirtualRegisterId(2)),
            "redefined CaseParameter must be multi-def"
        );
        assert!(
            !multi_def.contains(&VirtualRegisterId(3)),
            "pure multi-predecessor BlockParameter must stay single-def"
        );
    }

    // 2. `strength_reduce_constant_multiplies`: a constant MaterializeI64 into a pure vreg
    //    is strength-reduced, while one into a CaseParameter vreg must not be reduced.
    for is_case_parameter in [false, true] {
        let case_edge = is_case_parameter.then(|| {
            make_case_edge(
                0,
                SelectedCasePayloadTransport::Registers {
                    argument: VirtualRegisterId(0),
                    parameter: VirtualRegisterId(1),
                },
            )
        });
        let mut function = fixture.function(
            fixture.i64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(10, 0)),
                (2, scratch_origin(11, 2)),
            ]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.materialize_u64(10, 3, 1)],
                    make_jump(1, 1, 2, 1, vec![], case_edge),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![fixture.instruction(
                        11,
                        Kind::WrappingMultiplyI64,
                        keys.multiply_i64,
                        &[0, 1, 2],
                    )],
                    fixture.return_unit(2, 2),
                ),
            ],
        );
        let changed = super::strength_reduce::strength_reduce_constant_multiplies(
            &mut function,
            &fixture.environment,
            keys,
            fixture.gpr_class,
        );
        if is_case_parameter {
            assert!(
                !changed,
                "CaseParameter redefined by MaterializeI64 must not be strength-reduced as constant"
            );
        } else {
            assert!(
                changed,
                "single-def MaterializeI64(3) multiply must be strength-reduced"
            );
        }
    }

    // 3. `licm::hoist_loop_invariants`: MaterializeI64 into a pure vreg hoists to the preheader,
    //    while one writing an ActivationOwner vreg must stay inside the loop.
    for is_activation_owner in [false, true] {
        let origin = if is_activation_owner {
            VirtualRegisterOrigin::ActivationOwner
        } else {
            scratch_origin(10, 0)
        };
        let mut function = four_block_loop(
            &fixture,
            vec![fixture.i64_register(0, origin)],
            vec![fixture.materialize_u64(10, 42, 0)],
            3,
            4,
        );
        let hoisted = super::licm::hoist_loop_invariants(
            &mut function,
            &fixture.environment,
            vector_class,
            |_| 0,
            |_| false,
        );
        if is_activation_owner {
            assert!(
                !hoisted,
                "LICM must not hoist an instruction writing an ActivationOwner vreg"
            );
        } else {
            assert!(
                hoisted,
                "LICM must hoist a pure loop-invariant MaterializeI64 to the preheader"
            );
        }
    }

    // 4. `flag_reuse`: a boolean also defined by an `Unmaterialized` case payload parameter
    //    must be treated as multi-def so dead-code cleanup does not delete `MaterializeBooleanEqual`.
    for is_case_parameter in [false, true] {
        let case_edge = is_case_parameter.then(|| {
            make_case_edge(
                0,
                SelectedCasePayloadTransport::Unmaterialized {
                    parameter: VirtualRegisterId(2),
                },
            )
        });
        let mut function = fixture.function(
            fixture.i64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, scratch_origin(11, 0)),
                (3, scratch_origin(13, 2)),
            ]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![
                        fixture.compare_i64(10, 0, 1),
                        fixture.instruction(
                            11,
                            Kind::MaterializeBooleanEqual,
                            keys.materialize_boolean,
                            &[2],
                        ),
                        fixture.compare_zero(12, 2),
                        fixture.instruction(
                            13,
                            Kind::SelectI64 {
                                condition: selected_instructions::SelectI64Condition::NotEqual,
                            },
                            keys.select_i64.unwrap(),
                            &[0, 1, 3],
                        ),
                    ],
                    make_jump(1, 1, 2, 1, vec![], case_edge),
                ),
                block_from_raw_ids(1, 2, vec![], fixture.return_unit(2, 2)),
            ],
        );
        super::if_convert::fold_select_flag_reuse(&mut function, &fixture.environment, keys);
        let has_materialize_boolean = function.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::MaterializeBooleanEqual));
        if is_case_parameter {
            assert!(
                has_materialize_boolean,
                "MaterializeBooleanEqual targeting a CaseParameter vreg must not be deleted as dead"
            );
        } else {
            assert!(
                !has_materialize_boolean,
                "MaterializeBooleanEqual with no remaining uses should be eliminated after flag reuse"
            );
        }
    }
}

#[test]
fn loop_scalar_promotion_promotes_mutable_struct_field_and_refuses_overlapping_widths() {
    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let vector_class = fixture.vector_register_class();

    let build_loop_function = |with_overlapping_load64: bool| {
        let place_mutable = PlaceId::new(1).unwrap();
        let struct_type = StructuralTypeId::new(1).unwrap();
        let mut body_instructions = vec![
            fixture.instruction(
                10,
                Kind::Load32 { byte_offset: 4 },
                keys.load32.unwrap(),
                &[0, 1],
            ),
            fixture.instruction(
                11,
                Kind::WrappingAddI64Immediate { offset: 1 },
                keys.add_i64_immediate,
                &[1, 2],
            ),
            fixture.instruction(
                12,
                Kind::Store {
                    byte_offset: 4,
                    byte_size: 4,
                },
                keys.store.unwrap(),
                &[0, 2],
            ),
        ];
        if with_overlapping_load64 {
            body_instructions.push(fixture.instruction(
                15,
                Kind::Load64 { byte_offset: 0 },
                keys.load64.unwrap(),
                &[0, 3],
            ));
        }
        body_instructions.push(fixture.compare_zero(13, 2));

        let mut function = fixture.function(
            vec![
                structural_parameter_register(
                    VirtualRegisterId(0),
                    fixture.gpr_class,
                    unsigned_u64(),
                    place_mutable,
                    0,
                ),
                fixture.u64_register(1, scratch_origin(10, 1)),
                fixture.u64_register(2, scratch_origin(11, 1)),
                fixture.u64_register(3, scratch_origin(15, 1)),
            ],
            vec![
                block_from_raw_ids(0, 1, vec![], fixture.jump(1, 1, 2, 1)),
                block_from_raw_ids(
                    1,
                    2,
                    body_instructions,
                    fixture.branch_nonzero(
                        14,
                        successor_from_raw_ids(1, 2, 2),
                        successor_from_raw_ids(2, 3, 3),
                    ),
                ),
                block_from_raw_ids(
                    2,
                    3,
                    vec![],
                    return_terminator(
                        fixture.instruction(20, Kind::ReturnUnit, keys.return_unit, &[]),
                        4,
                    ),
                ),
            ],
        );
        let contracts = Arc::make_mut(&mut function.contracts);
        contracts.structural = Some(structural_contract(
            vec![],
            vec![legalized_structural_parameter(
                place_mutable,
                0,
                struct_type,
                StructuralAccess::MutableBorrow,
            )],
        ));
        contracts.memory_accesses = vec![
            block_memory_access(
                10,
                2,
                place_mutable,
                4,
                4,
                SelectedMemoryAccessRole::ReadPlace,
            ),
            block_memory_access(
                12,
                2,
                place_mutable,
                4,
                4,
                SelectedMemoryAccessRole::WritePlace,
            ),
        ];
        function
    };

    // Positive: non-overlapping mutable struct field is promoted out of the loop.
    let mut promoted_function = build_loop_function(false);
    assert!(super::licm::hoist_loop_invariants(
        &mut promoted_function,
        &fixture.environment,
        vector_class,
        |_| 0,
        |_| false,
    ));
    assert!(
        promoted_function.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::Load32 { byte_offset: 4 })),
        "preheader must load the promoted field once"
    );
    assert!(
        !promoted_function.blocks[1]
            .instructions
            .iter()
            .any(|instruction| matches!(
                instruction.kind,
                Kind::Load32 { .. } | Kind::Store { .. }
            )),
        "loop body must not reload or store the promoted field"
    );
    assert!(
        promoted_function.blocks[2]
            .instructions
            .iter()
            .any(|instruction| matches!(
                instruction.kind,
                Kind::Store {
                    byte_offset: 4,
                    byte_size: 4
                }
            )),
        "loop exit must write the promoted field back once"
    );

    // Negative: overlapping Load64 at offset 0 disqualifies the [4, 8) field.
    let mut overlap_function = build_loop_function(true);
    let changed = super::licm::hoist_loop_invariants(
        &mut overlap_function,
        &fixture.environment,
        vector_class,
        |_| 0,
        |_| false,
    );
    assert!(!changed);
    assert!(
        overlap_function.blocks[1]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::Store { byte_offset: 4, .. })),
        "overlapping field must remain stored inside the loop"
    );

    // Sub-word store promotion must use `keys.copy_i64`, matching the ISA machine-effect
    // declaration for `ZeroExtendU32` on both AArch64 and x86-64.
    let zero_extend = promoted_function.blocks[1]
        .instructions
        .iter()
        .find(|instruction| matches!(instruction.kind, Kind::ZeroExtendU32))
        .expect("promoted sub-word store must emit ZeroExtendU32");
    assert_eq!(
        zero_extend.constraint, keys.copy_i64,
        "promoted sub-word store must emit ZeroExtendU32 with copy_i64 constraint"
    );
    assert_eq!(
        keys.for_semantic(selected_instructions::MachineSemanticKind::ZeroExtendU32),
        Some(zero_extend.constraint)
    );
    let aarch64_catalog = selected_instruction_analyses::prepared_machine_effect_catalog(
        fixture.environment.target(),
        fixture.environment.constraints(),
    )
    .unwrap();
    assert!(
        aarch64_catalog
            .catalog()
            .declarations
            .iter()
            .any(|declaration| {
                declaration.semantic == selected_instructions::MachineSemanticKind::ZeroExtendU32
                    && declaration.constraint == zero_extend.constraint
            }),
        "AArch64 machine-effect catalog must declare (ZeroExtendU32, {:?})",
        zero_extend.constraint
    );
}

#[test]
fn loop_scalar_promotion_enforces_x86_flags_sparse_settlements_and_untracked_aliasing() {
    use selected_instructions::SelectedBoundarySettlement;

    let fixture = SelectedIrFixture::linux_x64();
    let keys = &fixture.keys;
    let vector_class = fixture.vector_register_class();

    let build_x86_function = |store_after_compare: bool,
                              with_untracked_rostered_store: bool,
                              sparse_settled_body: bool| {
        let place_mutable = PlaceId::new(1).unwrap();
        let struct_type = StructuralTypeId::new(1).unwrap();
        let store_key = keys.store.unwrap();
        let load_instruction = fixture.instruction(
            10,
            Kind::Load32 { byte_offset: 4 },
            keys.load32.unwrap(),
            &[0, 1],
        );
        let add_instruction = fixture.instruction(
            11,
            Kind::WrappingAddI64Immediate { offset: 1 },
            keys.add_i64_immediate,
            &[1, 2],
        );
        let store_instruction = fixture.instruction(
            12,
            Kind::Store {
                byte_offset: 4,
                byte_size: 4,
            },
            store_key,
            &[0, 2],
        );
        let comparison_instruction = fixture.compare_zero(13, 2);

        let mut body_instructions = vec![load_instruction, add_instruction];
        if with_untracked_rostered_store {
            body_instructions.push(fixture.instruction(
                15,
                Kind::WrappingAddI64,
                keys.add_i64,
                &[0, 2, 3],
            ));
            body_instructions.push(fixture.instruction(
                16,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                store_key,
                &[3, 2],
            ));
        }
        if store_after_compare {
            body_instructions.push(comparison_instruction);
            body_instructions.push(store_instruction);
        } else {
            body_instructions.push(store_instruction);
            body_instructions.push(comparison_instruction);
        }

        let (preheader_id, header_id, exit_id) = if sparse_settled_body {
            (10, 20, 30)
        } else {
            (0, 1, 2)
        };
        let mut function = fixture.function(
            vec![
                structural_parameter_register(
                    VirtualRegisterId(0),
                    fixture.gpr_class,
                    unsigned_u64(),
                    place_mutable,
                    0,
                ),
                fixture.u64_register(1, scratch_origin(10, 1)),
                fixture.u64_register(2, scratch_origin(11, 1)),
                fixture.u64_register(3, scratch_origin(15, 2)),
            ],
            vec![
                block_from_raw_ids(preheader_id, 1, vec![], fixture.jump(1, header_id, 2, 1)),
                block_from_raw_ids(
                    header_id,
                    2,
                    body_instructions,
                    fixture.branch_nonzero(
                        14,
                        successor_from_raw_ids(header_id, 2, 2),
                        successor_from_raw_ids(exit_id, 3, 3),
                    ),
                ),
                block_from_raw_ids(
                    exit_id,
                    3,
                    vec![],
                    return_terminator(
                        fixture.instruction(20, Kind::ReturnUnit, keys.return_unit, &[]),
                        4,
                    ),
                ),
            ],
        );
        function.entry_block = SelectedBlockId(preheader_id);
        let contracts = Arc::make_mut(&mut function.contracts);
        contracts.structural = Some(structural_contract(
            vec![],
            vec![legalized_structural_parameter(
                place_mutable,
                0,
                struct_type,
                StructuralAccess::MutableBorrow,
            )],
        ));
        contracts.memory_accesses = vec![
            block_memory_access(
                10,
                2,
                place_mutable,
                4,
                4,
                SelectedMemoryAccessRole::ReadPlace,
            ),
            block_memory_access(
                12,
                2,
                place_mutable,
                4,
                4,
                SelectedMemoryAccessRole::WritePlace,
            ),
        ];
        if with_untracked_rostered_store {
            contracts.memory_accesses.push(block_memory_access(
                16,
                2,
                place_mutable,
                0,
                4,
                SelectedMemoryAccessRole::WritePlace,
            ));
        }
        if sparse_settled_body {
            contracts
                .boundary_settlements
                .push(SelectedBoundarySettlement {
                block: SelectedBlockId(header_id),
                instruction_index: 0,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: EdgeId::new(1).unwrap(),
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: semantic_vocabulary::ValueId::new(1).unwrap(),
                    },
            });
        }
        function
    };

    // 1. On x86-64, a sub-word store sitting between CompareI64Zero and
    //    ConditionalBranchNonZero promotes safely to ZeroExtendU32 (`mov r32, r32`),
    //    which uses `keys.copy_i64` with empty clobbers and preserves condition_flags.
    let mut live_flags_function = build_x86_function(true, false, false);
    assert!(
        super::licm::hoist_loop_invariants(
            &mut live_flags_function,
            &fixture.environment,
            vector_class,
            |_| 0,
            |_| false
        ),
        "sub-word promotion with flag-preserving ZeroExtendU32 (copy_i64) must succeed"
    );
    let zero_extend = live_flags_function.blocks[1]
        .instructions
        .iter()
        .find(|instruction| matches!(instruction.kind, Kind::ZeroExtendU32))
        .expect("promoted sub-word store must emit ZeroExtendU32");
    assert_eq!(zero_extend.constraint, keys.copy_i64);
    assert!(zero_extend.clobbers.is_empty());
    let x86_catalog = selected_instruction_analyses::prepared_machine_effect_catalog(
        fixture.environment.target(),
        fixture.environment.constraints(),
    )
    .unwrap();
    assert!(
        x86_catalog
            .catalog()
            .declarations
            .iter()
            .any(|declaration| {
                declaration.semantic == selected_instructions::MachineSemanticKind::ZeroExtendU32
                    && declaration.constraint == zero_extend.constraint
            }),
        "x86-64 machine-effect catalog must declare (ZeroExtendU32, {:?})",
        zero_extend.constraint
    );

    // 2. An untracked rostered store to the same place via derived pointer
    //    must disqualify promotion of that place.
    let mut alias_function = build_x86_function(false, true, false);
    assert!(
        !super::licm::hoist_loop_invariants(
            &mut alias_function,
            &fixture.environment,
            vector_class,
            |_| 0,
            |_| false
        ),
        "must refuse promotion when an untracked rostered store mutates the same place"
    );

    // 3. A boundary settlement on a loop block with sparse SelectedBlockId(20)
    //    must refuse promotion (settled_blocks is keyed by block.id.0, not index).
    let mut settled_function = build_x86_function(false, false, true);
    assert!(
        !super::licm::hoist_loop_invariants(
            &mut settled_function,
            &fixture.environment,
            vector_class,
            |_| 0,
            |_| false
        ),
        "must refuse promotion on settled loop blocks even with sparse SelectedBlockId"
    );
}
