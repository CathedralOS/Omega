// Tests for AoS/SoA interleave/deinterleave, general i16x8 shuffles, x86
// table-lookup index sanitization, local vector half forwarding, and external
// store coalescing guards.

use super::*;

#[test]
fn promotes_deinterleave3_to_interleave4_rgb_without_stack_round_trip() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store64_key = keys.store64.unwrap();
    let store8_key = keys.store.unwrap();
    let d3_key = keys.packed_deinterleave3_u8x16.unwrap();
    let i4_key = keys.packed_interleave4_u8x16.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let store8_row = env.constraint(store8_key).unwrap();
    let d3_row = env.constraint(d3_key).unwrap();
    let i4_row = env.constraint(i4_key).unwrap();
    let gpr = fa_row.operands[0].class;

    let slot_rgb = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_rgba = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };

    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let lp_rgb = VirtualRegisterId(2);
    let lp_rgba = VirtualRegisterId(3);
    let c_ff = VirtualRegisterId(4);
    let mut vregs = vec![
        VirtualRegister {
            id: ext_in,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ext_out,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(lp_rgb, gpr, SelectedInstructionId(0), 0),
        make_vreg(lp_rgba, gpr, SelectedInstructionId(1), 0),
        make_vreg(c_ff, gpr, SelectedInstructionId(3), 0),
    ];

    let mut insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_rgb),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_rgb)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_rgba),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_rgba)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::PackedDeinterleave3U8x16,
            constraint: d3_key,
            operands: vec![op_from(d3_row, 0, ext_in), op_from(d3_row, 1, lp_rgb)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(u128::from(u64::MAX)),
            },
            constraint: keys.materialize_i64,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: c_ff,
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let mut next_id = 4u32;
    // Copy 3 x 16B planes (6 x 8B) from slot_rgb -> slot_rgba via Load64 + Store(8).
    for w in 0..6u32 {
        let tmp = VirtualRegisterId(5 + w);
        let load_id = SelectedInstructionId(next_id);
        next_id += 1;
        vregs.push(make_vreg(tmp, gpr, load_id, 1));
        insts.push(SelectedInstruction {
            id: load_id,
            kind: SelectedInstructionKind::Load64 { byte_offset: w * 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, lp_rgb), op_from(load64_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        let store_id = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: store_id,
            kind: SelectedInstructionKind::Store {
                byte_offset: w * 8,
                byte_size: 8,
            },
            constraint: store8_key,
            operands: vec![op_from(store8_row, 0, lp_rgba), op_from(store8_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    // Alpha channel [48..64] set to 0xFF via Store64.
    for off in [48u32, 56u32] {
        let sid = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: sid,
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_rgba),
                byte_offset: off,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, c_ff)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    insts.push(SelectedInstruction {
        id: SelectedInstructionId(next_id),
        kind: SelectedInstructionKind::PackedInterleave4U8x16,
        constraint: i4_key,
        operands: vec![op_from(i4_row, 0, lp_rgba), op_from(i4_row, 1, ext_out)],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::default(),
    });
    next_id += 1;

    let func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: slot_rgb,
                byte_size: 48,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_rgba,
                byte_size: 64,
                alignment: 16,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(next_id),
        keys.return_i64,
    );
    let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
    simd_lowering_verifier::verify_simd_lowering(
        &out,
        NativeTarget::linux_arm64(),
        simd_lowering_verifier::SimdLoweringRequest {
            machine: out.machine,
            required_bits: 128,
            proof: simd_lowering_verifier::SimdProof::Neon {
                features: target::Aarch64FeatureSet::BASELINE_AARCH64,
                allow_composition: false,
            },
        },
    )
    .unwrap();
    let kinds: Vec<_> = out.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedInterleave4U8x16RegsToMem),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedFromGpr64Pair),
        "kinds={kinds:?}"
    );
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Store64 { .. }
                | SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedStore128 { .. }
        )),
        "expected zero stack round-trips, kinds={kinds:?}"
    );
}

#[test]
fn coalesces_promoted_interleave_regs_to_mem_packed_load_store128_staging() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let d4_key = keys.packed_deinterleave4_u8x16.unwrap();
    let i4_key = keys.packed_interleave4_u8x16.unwrap();
    let i3_key = keys.packed_interleave3_u8x16.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let d4_row = env.constraint(d4_key).unwrap();
    let i4_row = env.constraint(i4_key).unwrap();
    let i3_row = env.constraint(i3_key).unwrap();
    let gpr = fa_row.operands[0].class;
    let vec128 = load128_row.operands[1].class;

    for (use_interleave4, n_vecs, interleave_kind, interleave_key, interleave_row, expected_kind) in [
        (
            true,
            4u32,
            SelectedInstructionKind::PackedInterleave4U8x16,
            i4_key,
            i4_row,
            SelectedInstructionKind::PackedInterleave4U8x16RegsToMem,
        ),
        (
            false,
            3u32,
            SelectedInstructionKind::PackedInterleave3U8x16,
            i3_key,
            i3_row,
            SelectedInstructionKind::PackedInterleave3U8x16RegsToMem,
        ),
    ] {
        let slot_planar = LocalStorageSlotId::Inlined {
            call_site: 1,
            slot_index: 0,
        };
        let slot_tmp = LocalStorageSlotId::Inlined {
            call_site: 1,
            slot_index: 1,
        };
        let ext_in = VirtualRegisterId(0);
        let ext_out = VirtualRegisterId(1);
        let lp_planar = VirtualRegisterId(2);
        let lp_tmp = VirtualRegisterId(3);

        let mut vregs = vec![
            VirtualRegister {
                id: ext_in,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: ext_out,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            make_vreg(lp_planar, gpr, SelectedInstructionId(0), 0),
            make_vreg(lp_tmp, gpr, SelectedInstructionId(1), 0),
        ];

        let mut insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_planar),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, lp_planar)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_tmp),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, lp_tmp)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::PackedDeinterleave4U8x16,
                constraint: d4_key,
                operands: vec![op_from(d4_row, 0, ext_in), op_from(d4_row, 1, lp_planar)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: interleave_kind,
                constraint: interleave_key,
                operands: vec![
                    op_from(interleave_row, 0, lp_planar),
                    op_from(interleave_row, 1, lp_tmp),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let mut next_id = 4u32;
        for chunk in 0..n_vecs {
            let vreg = VirtualRegisterId(4 + chunk);
            let load_id = SelectedInstructionId(next_id);
            next_id += 1;
            vregs.push(make_vreg(vreg, vec128, load_id, 1));
            insts.push(SelectedInstruction {
                id: load_id,
                kind: SelectedInstructionKind::PackedLoad128 {
                    byte_offset: chunk * 16,
                },
                constraint: load128_key,
                operands: vec![
                    op_from(load128_row, 0, lp_tmp),
                    op_from(load128_row, 1, vreg),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
            let store_id = SelectedInstructionId(next_id);
            next_id += 1;
            insts.push(SelectedInstruction {
                id: store_id,
                kind: SelectedInstructionKind::PackedStore128 {
                    byte_offset: chunk * 16,
                },
                constraint: store128_key,
                operands: vec![
                    op_from(store128_row, 0, ext_out),
                    op_from(store128_row, 1, vreg),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
        }

        let func = base_function(
            vec![
                SelectedLocalStorageSlot {
                    id: slot_planar,
                    byte_size: 64,
                    alignment: 16,
                },
                SelectedLocalStorageSlot {
                    id: slot_tmp,
                    byte_size: n_vecs * 16,
                    alignment: 16,
                },
            ],
            vregs,
            insts,
            SelectedInstructionId(next_id),
            keys.return_i64,
        );
        let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
        let block = &out.blocks[0];
        let kinds: Vec<_> = block.instructions.iter().map(|i| i.kind).collect();
        let st_inst = block
            .instructions
            .iter()
            .find(|i| i.kind == expected_kind)
            .unwrap_or_else(|| {
                panic!("expected {expected_kind:?} (use_interleave4={use_interleave4}), kinds={kinds:?}")
            });
        assert_eq!(
            st_inst.operands[0].virtual_register, ext_out,
            "expected direct write to ext_out without stack temp"
        );
        assert!(
            !kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::PackedLoad128 { .. }
                    | SelectedInstructionKind::PackedStore128 { .. }
            )),
            "expected zero PackedLoad128/PackedStore128 staging copies, kinds={kinds:?}"
        );
    }
}

#[test]
fn promotes_deinterleave4_to_interleave3_rgba_without_stack_round_trip() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store8_key = keys.store.unwrap();
    let d4_key = keys.packed_deinterleave4_u8x16.unwrap();
    let i3_key = keys.packed_interleave3_u8x16.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store8_row = env.constraint(store8_key).unwrap();
    let d4_row = env.constraint(d4_key).unwrap();
    let i3_row = env.constraint(i3_key).unwrap();
    let gpr = fa_row.operands[0].class;

    let slot_rgba = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_rgb = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };
    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let lp_rgba = VirtualRegisterId(2);
    let lp_rgb = VirtualRegisterId(3);
    let mut vregs = vec![
        VirtualRegister {
            id: ext_in,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ext_out,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(lp_rgba, gpr, SelectedInstructionId(0), 0),
        make_vreg(lp_rgb, gpr, SelectedInstructionId(1), 0),
    ];
    let mut insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_rgba),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_rgba)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_rgb),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_rgb)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::PackedDeinterleave4U8x16,
            constraint: d4_key,
            operands: vec![op_from(d4_row, 0, ext_in), op_from(d4_row, 1, lp_rgba)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];
    let mut next_id = 3u32;
    for w in 0..6u32 {
        let tmp = VirtualRegisterId(4 + w);
        let load_id = SelectedInstructionId(next_id);
        next_id += 1;
        vregs.push(make_vreg(tmp, gpr, load_id, 1));
        insts.push(SelectedInstruction {
            id: load_id,
            kind: SelectedInstructionKind::Load64 { byte_offset: w * 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, lp_rgba), op_from(load64_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        let store_id = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: store_id,
            kind: SelectedInstructionKind::Store {
                byte_offset: w * 8,
                byte_size: 8,
            },
            constraint: store8_key,
            operands: vec![op_from(store8_row, 0, lp_rgb), op_from(store8_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    insts.push(SelectedInstruction {
        id: SelectedInstructionId(next_id),
        kind: SelectedInstructionKind::PackedInterleave3U8x16,
        constraint: i3_key,
        operands: vec![op_from(i3_row, 0, lp_rgb), op_from(i3_row, 1, ext_out)],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::default(),
    });
    next_id += 1;

    let func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: slot_rgba,
                byte_size: 64,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_rgb,
                byte_size: 48,
                alignment: 16,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(next_id),
        keys.return_i64,
    );
    let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
    let kinds: Vec<_> = out.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedInterleave3U8x16RegsToMem),
        "kinds={kinds:?}"
    );
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedStore128 { .. }
        )),
        "expected zero stack round-trips, kinds={kinds:?}"
    );
}

#[test]
fn promotes_interleave4_u8x8_and_concat_u8x8_without_stack_round_trip() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store64_key = keys.store64.unwrap();
    let store_key = keys.store.unwrap();
    let concat_key = keys.packed_concat_u8x8.unwrap();
    let i4_u8x8_key = keys.packed_interleave4_u8x8.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let concat_row = env.constraint(concat_key).unwrap();
    let i4_row = env.constraint(i4_u8x8_key).unwrap();
    let gpr = fa_row.operands[0].class;

    let slot_pair = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_a = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };
    let slot_b = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 2,
    };
    let slot_cat = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 3,
    };

    let ext_in = VirtualRegisterId(0);
    let ext_out0 = VirtualRegisterId(1);
    let ext_out1 = VirtualRegisterId(2);
    let lp_pair = VirtualRegisterId(3);
    let lp_a = VirtualRegisterId(4);
    let lp_b = VirtualRegisterId(5);
    let lp_cat = VirtualRegisterId(6);
    let c_zero = VirtualRegisterId(7);
    let mut vregs = vec![
        VirtualRegister {
            id: ext_in,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ext_out0,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ext_out1,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(3).unwrap(),
                parameter_index: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(lp_pair, gpr, SelectedInstructionId(0), 0),
        make_vreg(lp_a, gpr, SelectedInstructionId(1), 0),
        make_vreg(lp_b, gpr, SelectedInstructionId(2), 0),
        make_vreg(lp_cat, gpr, SelectedInstructionId(3), 0),
        make_vreg(c_zero, gpr, SelectedInstructionId(4), 0),
    ];

    let mut insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_pair),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_pair)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_a)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_b)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_cat),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_cat)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            constraint: keys.materialize_i64,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: c_zero,
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];
    let mut next_id = 5u32;
    let mut next_vid = 8u32;
    // Dead zero-init strb on slot_pair before overwriting all 32 bytes.
    for byte_off in 0..32u32 {
        let sid = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: sid,
            kind: SelectedInstructionKind::Store {
                byte_offset: byte_off,
                byte_size: 1,
            },
            constraint: store_key,
            operands: vec![
                op_from(store_row, 0, lp_pair),
                op_from(store_row, 1, c_zero),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    // Load 4 x 8B words from ext_in and write into slot_pair (4 x 8B) + slot_a/slot_b.
    let mut words = Vec::new();
    for i in 0..4u32 {
        let w = VirtualRegisterId(next_vid);
        next_vid += 1;
        let lid = SelectedInstructionId(next_id);
        next_id += 1;
        vregs.push(make_vreg(w, gpr, lid, 1));
        insts.push(SelectedInstruction {
            id: lid,
            kind: SelectedInstructionKind::Load64 { byte_offset: i * 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, ext_in), op_from(load64_row, 1, w)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        let sid = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: sid,
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_pair),
                byte_offset: i * 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, w)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        words.push(w);
    }
    for (slot, word) in [(slot_a, words[0]), (slot_b, words[1])] {
        let sid = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: sid,
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, word)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    insts.push(SelectedInstruction {
        id: SelectedInstructionId(next_id),
        kind: SelectedInstructionKind::PackedInterleave4U8x8,
        constraint: i4_u8x8_key,
        operands: vec![op_from(i4_row, 0, lp_pair), op_from(i4_row, 1, ext_out0)],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::default(),
    });
    next_id += 1;
    insts.push(SelectedInstruction {
        id: SelectedInstructionId(next_id),
        kind: SelectedInstructionKind::PackedConcatU8x8,
        constraint: concat_key,
        operands: vec![
            op_from(concat_row, 0, lp_a),
            op_from(concat_row, 1, lp_b),
            op_from(concat_row, 2, lp_cat),
        ],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::default(),
    });
    next_id += 1;
    for half in 0..2u32 {
        let tmp = VirtualRegisterId(next_vid);
        next_vid += 1;
        let lid = SelectedInstructionId(next_id);
        next_id += 1;
        vregs.push(make_vreg(tmp, gpr, lid, 1));
        insts.push(SelectedInstruction {
            id: lid,
            kind: SelectedInstructionKind::Load64 {
                byte_offset: half * 8,
            },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, lp_cat), op_from(load64_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        let sid = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: sid,
            kind: SelectedInstructionKind::Store {
                byte_offset: half * 8,
                byte_size: 8,
            },
            constraint: store_row.key,
            operands: vec![op_from(store_row, 0, ext_out1), op_from(store_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }

    let func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: slot_pair,
                byte_size: 32,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_a,
                byte_size: 8,
                alignment: 8,
            },
            SelectedLocalStorageSlot {
                id: slot_b,
                byte_size: 8,
                alignment: 8,
            },
            SelectedLocalStorageSlot {
                id: slot_cat,
                byte_size: 16,
                alignment: 16,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(next_id),
        keys.return_i64,
    );
    let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
    let kinds: Vec<_> = out.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedInterleave4U8x8RegsToMem),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedConcatU8x8Reg),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
        "kinds={kinds:?}"
    );
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::Store { byte_size: 1, .. }
                | SelectedInstructionKind::Store64 { .. }
        )),
        "expected dead strb & Store64 eliminated, kinds={kinds:?}"
    );
}

#[test]
fn promotes_shuffle_general_i16x8_in_registers() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store64_key = keys.store64.unwrap();
    let store_key = keys.store.unwrap();
    let shuf_key = keys.packed_shuffle_general_i16x8.unwrap();
    let add_key = keys.packed_add_i16x8.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let shuf_row = env.constraint(shuf_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let gpr = fa_row.operands[0].class;

    let slot_a = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_b = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };
    let slot_s = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 2,
    };
    let slot_out = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 3,
    };
    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let lp_a = VirtualRegisterId(2);
    let lp_b = VirtualRegisterId(3);
    let lp_s = VirtualRegisterId(4);
    let lp_out = VirtualRegisterId(5);
    let c0 = VirtualRegisterId(6);
    let w0 = VirtualRegisterId(7);
    let w1 = VirtualRegisterId(8);
    let r0 = VirtualRegisterId(9);
    let r1 = VirtualRegisterId(10);

    let vregs = vec![
        VirtualRegister {
            id: ext_in,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ext_out,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(lp_a, gpr, SelectedInstructionId(0), 0),
        make_vreg(lp_b, gpr, SelectedInstructionId(1), 0),
        make_vreg(lp_s, gpr, SelectedInstructionId(2), 0),
        make_vreg(lp_out, gpr, SelectedInstructionId(3), 0),
        make_vreg(c0, gpr, SelectedInstructionId(4), 0),
        make_vreg(w0, gpr, SelectedInstructionId(5), 1),
        make_vreg(w1, gpr, SelectedInstructionId(6), 1),
        make_vreg(r0, gpr, SelectedInstructionId(13), 1),
        make_vreg(r1, gpr, SelectedInstructionId(14), 1),
    ];

    let lanes = [0, 8, 1, 9, 2, 10, 3, 11];
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_a)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_b)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_s),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_s)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_out),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_out)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            constraint: keys.materialize_i64,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: c0,
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, ext_in), op_from(load64_row, 1, w0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(6),
            kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, ext_in), op_from(load64_row, 1, w1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, w0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(8),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, w1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(9),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, c0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, c0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(11),
            kind: SelectedInstructionKind::PackedShuffleGeneralI16x8 { lanes },
            constraint: shuf_key,
            operands: vec![
                op_from(shuf_row, 0, lp_a),
                op_from(shuf_row, 1, lp_b),
                op_from(shuf_row, 2, lp_s),
                op_from(shuf_row, 3, c0),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::PackedAddI16x8,
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, lp_s),
                op_from(add_row, 1, lp_a),
                op_from(add_row, 2, lp_out),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(13),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, lp_out), op_from(load64_row, 1, r0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(14),
            kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, lp_out), op_from(load64_row, 1, r1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(15),
            kind: SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![op_from(store_row, 0, ext_out), op_from(store_row, 1, r0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(16),
            kind: SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![op_from(store_row, 0, ext_out), op_from(store_row, 1, r1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: slot_a,
                byte_size: 16,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_b,
                byte_size: 16,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_s,
                byte_size: 16,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_out,
                byte_size: 16,
                alignment: 16,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(17),
        keys.return_i64,
    );
    let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
    let kinds: Vec<_> = out.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedShuffleGeneralI16x8Reg { lanes }),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedAddI16x8Reg),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
        "kinds={kinds:?}"
    );
    assert!(
        !kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. })),
        "kinds={kinds:?}"
    );
}

#[test]
fn eliminates_dead_zero_init_and_slot_copy_chains_across_blocks() {
    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let load64_key = keys.load64.unwrap();
        let store64_key = keys.store64.unwrap();
        let store_key = keys.store.unwrap();
        let add_key = keys.packed_add_i16x8.unwrap();

        let fa_row = env.constraint(fa_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store64_row = env.constraint(store64_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let add_row = env.constraint(add_key).unwrap();
        let gpr = fa_row.operands[0].class;

        let slot_a = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let slot_b = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 1,
        };
        let ext_in = VirtualRegisterId(0);
        let ext_out = VirtualRegisterId(1);
        let c0 = VirtualRegisterId(2);
        let lp_a = VirtualRegisterId(3);
        let lp_b = VirtualRegisterId(4);
        let t0 = VirtualRegisterId(5);
        let t1 = VirtualRegisterId(6);
        let r0 = VirtualRegisterId(7);
        let r1 = VirtualRegisterId(8);

        let vregs = vec![
            VirtualRegister {
                id: ext_in,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: ext_out,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            make_vreg(c0, gpr, SelectedInstructionId(0), 0),
            make_vreg(lp_a, gpr, SelectedInstructionId(1), 0),
            make_vreg(lp_b, gpr, SelectedInstructionId(2), 0),
            make_vreg(t0, gpr, SelectedInstructionId(21), 1),
            make_vreg(t1, gpr, SelectedInstructionId(22), 1),
            make_vreg(r0, gpr, SelectedInstructionId(26), 1),
            make_vreg(r1, gpr, SelectedInstructionId(27), 1),
        ];

        // Block 0: zero-init slot_a via 16 x strb + 2 x Store64(0)
        let mut b0_insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                constraint: keys.materialize_i64,
                operands: vec![SelectedOperand {
                    operand: 0,
                    virtual_register: c0,
                    access: RegisterOperandAccess::Def,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_a),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, lp_a)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_b),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, lp_b)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        for i in 0..16u32 {
            b0_insts.push(SelectedInstruction {
                id: SelectedInstructionId(3 + i),
                kind: SelectedInstructionKind::Store {
                    byte_offset: i,
                    byte_size: 1,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, lp_a), op_from(store_row, 1, c0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        b0_insts.push(SelectedInstruction {
            id: SelectedInstructionId(19),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, c0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        b0_insts.push(SelectedInstruction {
            id: SelectedInstructionId(20),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, c0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });

        // Block 1: Load64(slot_a) -> Store(slot_b), then PackedAddI16x8(slot_b, ext_in, slot_b)
        let b1_insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(21),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load64_key,
                operands: vec![op_from(load64_row, 0, lp_a), op_from(load64_row, 1, t0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(22),
                kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
                constraint: load64_key,
                operands: vec![op_from(load64_row, 0, lp_a), op_from(load64_row, 1, t1)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(23),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, lp_b), op_from(store_row, 1, t0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(24),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, lp_b), op_from(store_row, 1, t1)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(25),
                kind: SelectedInstructionKind::PackedAddI16x8,
                constraint: add_key,
                operands: vec![
                    op_from(add_row, 0, lp_b),
                    op_from(add_row, 1, ext_in),
                    op_from(add_row, 2, lp_b),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        // Block 2: read slot_b via Load64 + Store(ext_out)
        let b2_insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(26),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load64_key,
                operands: vec![op_from(load64_row, 0, lp_b), op_from(load64_row, 1, r0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(27),
                kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
                constraint: load64_key,
                operands: vec![op_from(load64_row, 0, lp_b), op_from(load64_row, 1, r1)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(28),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, ext_out), op_from(store_row, 1, r0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(29),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, ext_out), op_from(store_row, 1, r1)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let mut func = base_function(
            vec![
                SelectedLocalStorageSlot {
                    id: slot_a,
                    byte_size: 16,
                    alignment: 16,
                },
                SelectedLocalStorageSlot {
                    id: slot_b,
                    byte_size: 16,
                    alignment: 16,
                },
            ],
            vregs,
            b0_insts,
            SelectedInstructionId(30),
            keys.return_i64,
        );
        func.blocks = vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: func.blocks[0].instructions.clone(),
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(31),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: selected_instructions::SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: b1_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(32),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: selected_instructions::SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(3).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: b2_insts,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(33),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_i64,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            },
        ]
        .into();

        let out = validate_selected_program(&env, target, func);
        let all_kinds: Vec<_> = out
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter().map(|i| i.kind))
            .collect();
        assert!(
            all_kinds.contains(&SelectedInstructionKind::PackedAddI16x8Reg),
            "target={target:?}, kinds={all_kinds:?}"
        );
        assert!(
            all_kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
            "target={target:?}, kinds={all_kinds:?}"
        );
        assert!(
            !all_kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::Store64 { .. }
                    | SelectedInstructionKind::Store { .. }
            )),
            "expected all local dead zero-inits and slot copies eliminated across blocks, kinds={all_kinds:?}"
        );
    }
}

#[test]
fn does_not_copy_propagate_edge_transfer_parameter_across_argument_def() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let copy_key = keys.copy_i64;
    let mat_key = keys.materialize_i64;
    let store_key = keys.store.unwrap();
    let jump_key = keys.jump;
    let copy_row = env.constraint(copy_key).unwrap();
    let mat_row = env.constraint(mat_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let gpr_class = copy_row.operands[0].class;

    // Loop block where `param` is an edge-transfer parameter, `saved = CopyI64(param)`,
    // `next_arg = MaterializeI64(1)` is passed back to `param` on the back-edge, and
    // `Store64(ext_ptr, saved)` observes `saved` after `next_arg` is defined.
    // Substituting `param` for `saved` would extend `param`'s live range across `next_arg`,
    // making the two members of the edge-transfer same-home component interfere in Stage 07.
    let ext_ptr = VirtualRegisterId(0);
    let param = VirtualRegisterId(1);
    let saved = VirtualRegisterId(2);
    let next_arg = VirtualRegisterId(3);
    let vregs = vec![
        VirtualRegister {
            id: ext_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: param,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                block: SelectedBlockId(0),
                parameter_index: 0,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: saved,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: next_arg,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(4).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![],
                edges: vec![EdgeId::new(1).unwrap()],
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: copy_key,
                    operands: vec![op_from(copy_row, 0, param), op_from(copy_row, 1, saved)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::for_sign(IntegerSign::Signed, 1).unwrap(),
                    },
                    constraint: mat_key,
                    operands: vec![op_from(mat_row, 0, next_arg)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    constraint: store_key,
                    operands: vec![op_from(store_row, 0, ext_ptr), op_from(store_row, 1, saved)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    block: SelectedBlockId(0),
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(1).unwrap(),
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    bindings: vec![selected_instructions::SelectedValueBinding {
                        semantic: target_vocabulary::ValueBinding {
                            argument: ValueId::new(4).unwrap(),
                            parameter: ValueId::new(2).unwrap(),
                            scalar_type: i64_ty(),
                        },
                        transport: selected_instructions::SelectedValueTransport::Registers {
                            argument: next_arg,
                            parameter: param,
                        },
                    }],
                    structural_bindings: vec![],
                    structural_case: None,
                    work: vec![],
                },
            },
        }]
        .into(),
    };

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let store_inst = func.blocks[0]
        .instructions
        .iter()
        .find(|inst| matches!(inst.kind, SelectedInstructionKind::Store { .. }))
        .expect("external store must survive");
    assert_eq!(
        store_inst.operands[1].virtual_register, saved,
        "edge-transfer parameter must not be copy-propagated across back-edge argument definition"
    );
}

#[test]
fn does_not_invert_boolean_branch_when_taken_target_is_entry_block() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let cmp_key = keys.compare_i64;
    let eq_key = keys.materialize_boolean;
    let cmpz_key = keys.compare_i64_zero;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;
    let cmp_row = env.constraint(cmp_key).unwrap();
    let eq_row = env.constraint(eq_key).unwrap();
    let cmpz_row = env.constraint(cmpz_key).unwrap();
    let gpr_class = cmp_row.operands[0].class;

    let lhs = VirtualRegisterId(0);
    let rhs = VirtualRegisterId(1);
    let flag = VirtualRegisterId(2);
    let vregs = vec![
        VirtualRegister {
            id: lhs,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: rhs,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 1,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: flag,
            scalar_type: ScalarType::Boolean,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![],
                edges: vec![EdgeId::new(1).unwrap(), EdgeId::new(2).unwrap()],
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::CompareI64,
                        constraint: cmp_key,
                        operands: vec![op_from(cmp_row, 0, lhs), op_from(cmp_row, 1, rhs)],
                        implicit_uses: vec![],
                        implicit_defs: cmp_row.implicit_defs.clone(),
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::MaterializeBooleanEqual,
                        constraint: eq_key,
                        operands: vec![op_from(eq_row, 0, flag)],
                        implicit_uses: eq_row.implicit_uses.clone(),
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: cmpz_key,
                        operands: vec![op_from(cmpz_row, 0, flag)],
                        implicit_uses: vec![],
                        implicit_defs: cmpz_row.implicit_defs.clone(),
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: br_key,
                        operands: vec![],
                        implicit_uses: env.constraint(br_key).unwrap().implicit_uses.clone(),
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    // Taken target loops back to entry_block (SelectedBlockId(0)).
                    // Inverting this branch would make entry_block a fallthrough target,
                    // violating Stage 12 `ordinary::derive_order`.
                    when_nonzero: selected_instructions::SelectedSuccessor {
                        block: SelectedBlockId(0),
                        role: selected_instructions::SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(1).unwrap(),
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                    when_zero: selected_instructions::SelectedSuccessor {
                        block: SelectedBlockId(1),
                        role: selected_instructions::SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(2).unwrap(),
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(2).unwrap(),
                },
            },
        ]
        .into(),
    };

    // Even when both paths join at the return block, their edge identities
    // differ. Dropping the equality test would select the other edge; folding
    // `MaterializeBooleanEqual + CompareI64Zero + ConditionalBranchNonZero`
    // into `ConditionalBranchZero` preserves both distinct edges.
    let mut joined = func.clone();
    if let SelectedTerminator::ConditionalBranch {
        when_nonzero,
        when_zero,
        ..
    } = &mut joined.blocks[0].terminator
    {
        when_nonzero.block = when_zero.block;
        when_nonzero.source_target = when_zero.source_target;
    }
    promote_and_simplify(std::slice::from_mut(&mut joined), &env).unwrap();
    let SelectedTerminator::ConditionalBranchZero {
        when_zero: joined_taken,
        when_nonzero: joined_fall,
        ..
    } = &joined.blocks[0].terminator
    else {
        panic!("expected ConditionalBranchZero preserving both distinct edges");
    };
    assert_eq!(joined_taken.psi_edge, Some(EdgeId::new(1).unwrap()));
    assert_eq!(joined_fall.psi_edge, Some(EdgeId::new(2).unwrap()));

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let SelectedTerminator::ConditionalBranchZero {
        when_zero,
        when_nonzero,
        ..
    } = &func.blocks[0].terminator
    else {
        panic!("expected ConditionalBranchZero without inverting taken entry_block");
    };
    assert_eq!(when_zero.block, SelectedBlockId(0));
    assert_eq!(when_nonzero.block, SelectedBlockId(1));
}

#[test]
fn aarch64_does_not_coalesce_unaligned_external_stores_above_255() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let mat_key = keys.materialize_i64;
    let store_key = keys.store.unwrap();
    let ret_key = keys.return_unit;
    let mat_row = env.constraint(mat_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let gpr_class = mat_row.operands[0].class;

    let ext_ptr = VirtualRegisterId(0);
    let zero = VirtualRegisterId(1);
    let vregs = vec![
        VirtualRegister {
            id: ext_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: zero,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            mat_key,
            mat_row,
            &[zero],
        ),
        // Offset 504 is 8-byte aligned (> 255, not 16-byte aligned): must NOT coalesce.
        mk(
            1,
            SelectedInstructionKind::Store {
                byte_offset: 504,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[ext_ptr, zero],
        ),
        mk(
            2,
            SelectedInstructionKind::Store {
                byte_offset: 512,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[ext_ptr, zero],
        ),
        // Offset 528 is 16-byte aligned (528 / 16 == 33 <= 4095): MAY coalesce into PackedStore128.
        mk(
            3,
            SelectedInstructionKind::Store {
                byte_offset: 528,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[ext_ptr, zero],
        ),
        mk(
            4,
            SelectedInstructionKind::Store {
                byte_offset: 536,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[ext_ptr, zero],
        ),
    ];
    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(5), ret_key);
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        !kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 504 }),
        "unaligned offset 504 > 255 cannot be encoded on AArch64: kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 528 }),
        "16-byte aligned offset 528 should still coalesce on AArch64: kinds={kinds:?}"
    );
}

#[test]
fn x86_masked_table_indices_require_a_low_nibble_in_every_lane() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::macos_x64())
        .unwrap();
    let keys = env.selected_keys();
    let and_key = keys.packed_bit_and_u8x16_reg.unwrap();
    let table_key = keys.packed_tbl_u8x16_reg.unwrap();
    let vector_class = env.constraint(and_key).unwrap().operands[0].class;
    let nibbles = 0x0f0f_0f0f_0f0f_0f0fu64;
    // A zeroing table index (0x9f) can become 0x1f after AND.
    for (hi, multiple_defs, needs_check) in [
        (nibbles, false, false),
        ((nibbles & !255) | 0x9f, false, true),
        (nibbles, true, true),
    ] {
        let mut instructions = Vec::new();
        let mut append = |kind, key, ids: &[u32]| {
            let row = env.constraint(key).unwrap();
            instructions.push(SelectedInstruction {
                id: SelectedInstructionId(instructions.len() as u32),
                kind,
                constraint: key,
                operands: ids
                    .iter()
                    .enumerate()
                    .map(|(i, &id)| op_from(row, i, VirtualRegisterId(id)))
                    .collect(),
                implicit_uses: row.implicit_uses.clone(),
                implicit_defs: row.implicit_defs.clone(),
                clobbers: row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            });
        };
        for (id, value) in [(1, nibbles), (2, hi)] {
            append(
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(value.into()),
                },
                keys.materialize_i64,
                &[id],
            );
        }
        append(
            SelectedInstructionKind::PackedFromGpr64Pair,
            keys.packed_from_gpr64_pair.unwrap(),
            &[1, 2, 3],
        );
        append(
            SelectedInstructionKind::PackedBitAndU8x16Reg,
            and_key,
            &[0, 3, 4],
        );
        append(
            SelectedInstructionKind::PackedTblU8x16Reg,
            table_key,
            &[0, 4, 5],
        );
        let mut registers = vec![VirtualRegister {
            id: VirtualRegisterId(0),
            class: vector_class,
            scalar_type: packed_vector_scalar_type(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        }];
        for instruction in &instructions {
            let dst = instruction.operands.last().unwrap();
            let mut register =
                make_vreg(dst.virtual_register, dst.class, instruction.id, dst.operand);
            if dst.class == vector_class {
                register.scalar_type = packed_vector_scalar_type();
            }
            registers.push(register);
        }
        let mut function = base_function(
            vec![],
            registers,
            instructions,
            SelectedInstructionId(5),
            keys.return_i64,
        );
        let mut next_instruction = 6;
        let mut next_register = 6;
        assert!(cleanup::split_x86_tbl_u8x16(
            &mut function,
            &env,
            &keys,
            None,
            vector_class,
            |v| multiple_defs && v == VirtualRegisterId(3),
            (
                &mut next_instruction,
                &mut next_register,
                &mut InstSet::new()
            )
        ));
        let block = &function.blocks[0];
        assert_eq!(
            block
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::PackedSanitizeTblIndicesU8x16Reg),
            needs_check
        );
        let lookup = block.instructions.last().unwrap();
        assert_eq!(lookup.kind, SelectedInstructionKind::PackedTblU8x16RawReg);
        assert_eq!(
            lookup.operands[1].virtual_register,
            VirtualRegisterId(if needs_check { 6 } else { 4 })
        );
    }
}

#[test]
fn x86_table_indices_require_sixteen_proved_literal_bytes() {
    use operation_evidence::provenance::PsiProvenance;
    use selected_instructions::SelectedImageAddressReference as Image;
    use semantic_vocabulary::{OperationId, PlaceId};
    use target_vocabulary::{NativeByteLiteral, NativeFunctionPublication, NativePublicationFacts};

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let table_key = keys.packed_tbl_u8x16_reg.unwrap();
    let vector_class = env.constraint(table_key).unwrap().operands[0].class;
    let operation = OperationId::new(1).unwrap();
    let place = PlaceId::new(1).unwrap();
    let owner = MachineId::new(2).unwrap();
    let direct = Image::ByteLiteral { operation, place };
    let inlined = Image::InlinedByteLiteral {
        owner,
        operation,
        place,
    };
    let mask = |id| Image::InlinedByteLiteral {
        owner: MachineId::new(id).unwrap(),
        operation,
        place,
    };
    let wrong = Image::ByteLiteral {
        operation,
        place: PlaceId::new(2).unwrap(),
    };
    // The same operation number in the callee has a different selector.
    let source = |id, last| {
        let mut bytes = [15u8; 17];
        if id >= 3 {
            bytes[1..].copy_from_slice(&[
                0, 128, 1, 255, 2, 128, 3, 128, 4, 128, 5, 128, 6, 128, 7, last,
            ]);
            if id == 5 {
                bytes[15] = 6;
            }
        } else {
            bytes[16] = last;
        }
        NativeFunctionPublication {
            machine: MachineId::new(id).unwrap(),
            operation_count: 1,
            sites: vec![(PsiProvenance::Operation(operation), 0)],
            byte_literals: vec![NativeByteLiteral {
                operation,
                place,
                alignment: 1,
                bytes: Arc::from(bytes),
            }],
            call_targets: Vec::new(),
        }
    };
    let facts = NativePublicationFacts::seal(
        vec![
            source(1, 128),
            source(2, 16),
            source(3, 128),
            source(4, 0),
            source(5, 128),
        ],
        Default::default(),
    )
    .unwrap();
    for (reference, byte_offset, multi, check) in [
        (direct, 1, None, false),
        (inlined, 1, None, true),
        (inlined, 0, None, false),
        (direct, 2, None, true),
        (direct, u32::MAX, None, true),
        (wrong, 0, None, true),
        (direct, 0, Some(0), true),
        (mask(3), 1, None, false),
        (mask(4), 1, None, false),
        (mask(5), 1, None, false),
    ] {
        let mut registers = Vec::new();
        let mut instructions = Vec::new();
        for (kind, key, ids) in [
            (
                SelectedInstructionKind::ImageAddress { reference },
                keys.byte_literal_image_address.unwrap(),
                &[0u32][..],
            ),
            (
                SelectedInstructionKind::PackedLoad128 { byte_offset },
                keys.packed_load_128.unwrap(),
                &[0, 1],
            ),
            (
                SelectedInstructionKind::PackedTblU8x16Reg,
                table_key,
                &[1, 1, 2],
            ),
        ] {
            let row = env.constraint(key).unwrap();
            let id = SelectedInstructionId(instructions.len() as u32);
            let operands: Vec<_> = ids
                .iter()
                .enumerate()
                .map(|(i, &v)| op_from(row, i, VirtualRegisterId(v)))
                .collect();
            let dst = operands.last().unwrap();
            let mut register = make_vreg(dst.virtual_register, dst.class, id, dst.operand);
            if dst.class == vector_class {
                register.scalar_type = packed_vector_scalar_type();
            }
            registers.push(register);
            instructions.push(SelectedInstruction {
                id,
                kind,
                constraint: key,
                operands,
                implicit_uses: row.implicit_uses.clone(),
                implicit_defs: row.implicit_defs.clone(),
                clobbers: row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        let mut function = base_function(
            vec![],
            registers,
            instructions,
            SelectedInstructionId(3),
            keys.return_unit,
        );
        let mut folded_loads = InstSet::new();
        assert!(cleanup::split_x86_tbl_u8x16(
            &mut function,
            &env,
            &keys,
            Some(&facts),
            vector_class,
            |v| multi == Some(v.0),
            (&mut 4, &mut 3, &mut folded_loads)
        ));
        assert_eq!(
            folded_loads.contains(&SelectedInstructionId(1)),
            reference == mask(3)
        );
        let instructions = &function.blocks[0].instructions;
        assert_eq!(
            instructions
                .iter()
                .any(|inst| inst.kind == SelectedInstructionKind::PackedSanitizeTblIndicesU8x16Reg),
            check
        );
        let lookup = instructions.last().unwrap();
        if reference == mask(3) {
            assert_eq!(
                lookup.kind,
                SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
            );
            assert_eq!(lookup.operands.len(), 2);
            assert_eq!(lookup.operands[0].virtual_register, VirtualRegisterId(1));
            assert_eq!(lookup.operands[1].virtual_register, VirtualRegisterId(2));
            continue;
        }
        assert_eq!(lookup.kind, SelectedInstructionKind::PackedTblU8x16RawReg);
        assert_eq!(
            lookup.operands[1].virtual_register,
            VirtualRegisterId(if check { 3 } else { 1 })
        );
    }
}

#[test]
fn forwards_local_vec128_low_and_high_halves_to_widen_without_stack_roundtrip() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let load64_key = keys.packed_load_64_zero_extend.unwrap();
    let widen_key = keys.packed_widen_u8x8_to_i16x8_reg.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let widen_row = env.constraint(widen_key).unwrap();
    let gpr = fa_row.operands[0].class;
    let vec128 = load128_row.operands[1].class;

    let local_slot = LocalStorageSlotId::Inlined {
        call_site: 1,
        slot_index: 0,
    };
    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let local_ptr = VirtualRegisterId(2);
    let loaded_vec = VirtualRegisterId(3);
    let low_half = VirtualRegisterId(4);
    let widened_low = VirtualRegisterId(5);
    let high_half = VirtualRegisterId(6);
    let widened_high = VirtualRegisterId(7);

    let vregs = vec![
        VirtualRegister {
            id: ext_in,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ext_out,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(local_ptr, gpr, SelectedInstructionId(0), 0),
        VirtualRegister {
            scalar_type: packed_vector_scalar_type(),
            ..make_vreg(loaded_vec, vec128, SelectedInstructionId(1), 1)
        },
        VirtualRegister {
            scalar_type: packed_vector_scalar_type(),
            ..make_vreg(low_half, vec128, SelectedInstructionId(3), 1)
        },
        VirtualRegister {
            scalar_type: packed_vector_scalar_type(),
            ..make_vreg(widened_low, vec128, SelectedInstructionId(4), 1)
        },
        VirtualRegister {
            scalar_type: packed_vector_scalar_type(),
            ..make_vreg(high_half, vec128, SelectedInstructionId(6), 1)
        },
        VirtualRegister {
            scalar_type: packed_vector_scalar_type(),
            ..make_vreg(widened_high, vec128, SelectedInstructionId(7), 1)
        },
    ];

    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, local_ptr)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            constraint: load128_key,
            operands: vec![
                op_from(load128_row, 0, ext_in),
                op_from(load128_row, 1, loaded_vec),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            constraint: store128_key,
            operands: vec![
                op_from(store128_row, 0, local_ptr),
                op_from(store128_row, 1, loaded_vec),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, local_ptr),
                op_from(load64_row, 1, low_half),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
            constraint: widen_key,
            operands: vec![
                op_from(widen_row, 0, low_half),
                op_from(widen_row, 1, widened_low),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            constraint: store128_key,
            operands: vec![
                op_from(store128_row, 0, ext_out),
                op_from(store128_row, 1, widened_low),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(6),
            kind: SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 8 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, local_ptr),
                op_from(load64_row, 1, high_half),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
            constraint: widen_key,
            operands: vec![
                op_from(widen_row, 0, high_half),
                op_from(widen_row, 1, widened_high),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(8),
            kind: SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
            constraint: store128_key,
            operands: vec![
                op_from(store128_row, 0, ext_out),
                op_from(store128_row, 1, widened_high),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let func = base_function(
        vec![SelectedLocalStorageSlot {
            id: local_slot,
            byte_size: 16,
            alignment: 16,
        }],
        vregs,
        insts,
        SelectedInstructionId(9),
        keys.return_unit,
    );
    let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
    let kinds: Vec<_> = out.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedShiftRightBytesU8x16Reg { count: 8 }),
        "expected register byte shift for high half, kinds={kinds:?}"
    );
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                | SelectedInstructionKind::PackedStore128Frame { .. }
                | SelectedInstructionKind::PackedConcatU8x8Reg
        )),
        "expected zero local stack round-trips and no unnecessary low-half zero-ext, kinds={kinds:?}"
    );
}

#[test]
fn zero_extends_local_vec128_low_half_when_consumer_reads_full_128_bits() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let load64_key = keys.packed_load_64_zero_extend.unwrap();
    let add_key = keys.packed_add_i16x8_reg.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let gpr = fa_row.operands[0].class;
    let vec128 = load128_row.operands[1].class;

    let local_slot = LocalStorageSlotId::Inlined {
        call_site: 1,
        slot_index: 0,
    };
    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let local_ptr = VirtualRegisterId(2);
    let loaded_vec = VirtualRegisterId(3);
    let low_half = VirtualRegisterId(4);
    let summed_vec = VirtualRegisterId(5);

    let vregs = vec![
        VirtualRegister {
            id: ext_in,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ext_out,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(local_ptr, gpr, SelectedInstructionId(0), 0),
        VirtualRegister {
            scalar_type: packed_vector_scalar_type(),
            ..make_vreg(loaded_vec, vec128, SelectedInstructionId(1), 1)
        },
        VirtualRegister {
            scalar_type: packed_vector_scalar_type(),
            ..make_vreg(low_half, vec128, SelectedInstructionId(3), 1)
        },
        VirtualRegister {
            scalar_type: packed_vector_scalar_type(),
            ..make_vreg(summed_vec, vec128, SelectedInstructionId(4), 2)
        },
    ];

    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, local_ptr)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            constraint: load128_key,
            operands: vec![
                op_from(load128_row, 0, ext_in),
                op_from(load128_row, 1, loaded_vec),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            constraint: store128_key,
            operands: vec![
                op_from(store128_row, 0, local_ptr),
                op_from(store128_row, 1, loaded_vec),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, local_ptr),
                op_from(load64_row, 1, low_half),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::PackedAddI16x8Reg,
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, low_half),
                op_from(add_row, 1, loaded_vec),
                op_from(add_row, 2, summed_vec),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            constraint: store128_key,
            operands: vec![
                op_from(store128_row, 0, ext_out),
                op_from(store128_row, 1, summed_vec),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let func = base_function(
        vec![SelectedLocalStorageSlot {
            id: local_slot,
            byte_size: 16,
            alignment: 16,
        }],
        vregs,
        insts,
        SelectedInstructionId(6),
        keys.return_unit,
    );
    let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
    let kinds: Vec<_> = out.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedConcatU8x8Reg),
        "full-128-bit consumer must zero-extend the upper 8 bytes via PackedConcatU8x8Reg, kinds={kinds:?}"
    );
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                | SelectedInstructionKind::PackedStore128Frame { .. }
        )),
        "expected zero local stack round-trips, kinds={kinds:?}"
    );
}

#[test]
fn promotes_external_deinterleave3_and_forwards_across_disjoint_mutable_params() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let d3_key = keys.packed_deinterleave3_u8x16.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let add_key = keys.packed_add_u8x16_reg.unwrap();

    let d3_row = env.constraint(d3_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let gpr = load128_row.operands[0].class;
    let vec128 = load128_row.operands[1].class;

    let array48_type = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
    let place_p0 = semantic_vocabulary::PlaceId::new(10).unwrap();
    let place_p1 = semantic_vocabulary::PlaceId::new(11).unwrap();

    for disjoint_mutable_params in [true, false] {
        let src0 = VirtualRegisterId(0);
        let src1 = VirtualRegisterId(1);
        let dst_p0 = VirtualRegisterId(2);
        let dst_p1 = VirtualRegisterId(3);
        let out_ptr = VirtualRegisterId(4);
        let r0 = VirtualRegisterId(5);
        let r1 = VirtualRegisterId(6);
        let sum = VirtualRegisterId(7);

        let vregs = vec![
            VirtualRegister {
                id: src0,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: src1,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: dst_p0,
                scalar_type: i64_ty(),
                class: gpr,
                origin: if disjoint_mutable_params {
                    VirtualRegisterOrigin::StructuralParameter {
                        place: place_p0,
                        parameter_index: 2,
                    }
                } else {
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(3).unwrap(),
                        parameter_index: 2,
                    }
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: dst_p1,
                scalar_type: i64_ty(),
                class: gpr,
                origin: if disjoint_mutable_params {
                    VirtualRegisterOrigin::StructuralParameter {
                        place: place_p1,
                        parameter_index: 3,
                    }
                } else {
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(4).unwrap(),
                        parameter_index: 3,
                    }
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: out_ptr,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(5).unwrap(),
                    parameter_index: 4,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                scalar_type: packed_vector_scalar_type(),
                ..make_vreg(r0, vec128, SelectedInstructionId(2), 1)
            },
            VirtualRegister {
                scalar_type: packed_vector_scalar_type(),
                ..make_vreg(r1, vec128, SelectedInstructionId(3), 1)
            },
            VirtualRegister {
                scalar_type: packed_vector_scalar_type(),
                ..make_vreg(sum, vec128, SelectedInstructionId(4), 2)
            },
        ];

        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::PackedDeinterleave3U8x16,
                constraint: d3_key,
                operands: vec![op_from(d3_row, 0, src0), op_from(d3_row, 1, dst_p0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::PackedDeinterleave3U8x16,
                constraint: d3_key,
                operands: vec![op_from(d3_row, 0, src1), op_from(d3_row, 1, dst_p1)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                constraint: load128_key,
                operands: vec![op_from(load128_row, 0, dst_p0), op_from(load128_row, 1, r0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                constraint: load128_key,
                operands: vec![op_from(load128_row, 0, dst_p1), op_from(load128_row, 1, r1)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::PackedAddU8x16Reg,
                constraint: add_key,
                operands: vec![
                    op_from(add_row, 0, r0),
                    op_from(add_row, 1, r1),
                    op_from(add_row, 2, sum),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                constraint: store128_key,
                operands: vec![
                    op_from(store128_row, 0, out_ptr),
                    op_from(store128_row, 1, sum),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let mut func = base_function(
            vec![],
            vregs,
            insts,
            SelectedInstructionId(6),
            keys.return_unit,
        );
        if disjoint_mutable_params {
            let mk_param = |place, position| {
                let shape = calling_conventions::ValueShape {
                    class: calling_conventions::ValueClass::Integer,
                    byte_size: 8,
                    alignment: 8,
                };
                target_vocabulary::LegalizedCallUnitParameter {
                    semantic: terminal_psi::StructuralParameterDeclaration {
                        place,
                        position,
                        structural_type: array48_type,
                        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                        access: terminal_psi::StructuralAccess::MutableBorrow,
                        qualifications: vec![],
                        projected_qualifications: vec![],
                        additional_input_qualifications: vec![],
                    },
                    target: target_vocabulary::TargetStructuralParameter {
                        place,
                        structural_type: array48_type,
                        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                        access: terminal_psi::StructuralAccess::MutableBorrow,
                        projected_qualifications: vec![],
                        shape,
                        placement: calling_conventions::ValuePlacement {
                            shape,
                            locations: vec![],
                        },
                    },
                }
            };
            std::sync::Arc::make_mut(&mut func.contracts).structural =
                Some(target_vocabulary::LegalizedStructuralContract {
                    structural_types: vec![].into(),
                    structural_places: vec![],
                    parameters: vec![mk_param(place_p0, 2), mk_param(place_p1, 3)],
                    result: None,
                    entry_claims: vec![],
                    block_entry_claims: Vec::new(),
                    published_service_ceiling: vec![],
                });
        }

        let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
        let kinds: Vec<_> = out.blocks[0].instructions.iter().map(|i| i.kind).collect();
        let deint_count = kinds
            .iter()
            .filter(|k| {
                matches!(
                    k,
                    SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs
                )
            })
            .count();
        assert_eq!(
            deint_count, 2,
            "both external deinterleave3 ops should promote: {kinds:?}"
        );
        let load128_count = kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::PackedLoad128 { .. }))
            .count();
        if disjoint_mutable_params {
            assert_eq!(
                load128_count, 0,
                "disjoint mutable parameters must forward all PackedLoad128 ops: {kinds:?}"
            );
        } else {
            assert_eq!(
                load128_count, 1,
                "potentially aliasing external parameters must invalidate earlier p0 stores: {kinds:?}"
            );
        }
    }
}
