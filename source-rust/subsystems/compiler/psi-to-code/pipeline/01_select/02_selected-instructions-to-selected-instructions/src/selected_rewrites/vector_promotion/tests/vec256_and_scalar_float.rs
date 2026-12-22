// Unit tests for 256-bit vector promotion, scalar float register promotion,
// VZeroUpper placement around foreign calls, encoded-scalar specialization, and
// load-cache invalidation across CopyBytes and frame stores.

use super::*;

#[test]
fn folds_quad_external_load32_and_splat_to_packed_f32x4_on_x86_64_and_aarch64() {
    for target in [NativeTarget::windows_x64(), NativeTarget::linux_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let load32_key = keys.load32.unwrap();
        let store_key = keys.store.unwrap();
        let pack_mul_key = keys.packed_mul_f32x4.unwrap();
        let ret_key = keys.return_unit;

        let fa_row = env.constraint(fa_key).unwrap();
        let load32_row = env.constraint(load32_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let pack_mul_row = env.constraint(pack_mul_key).unwrap();

        let src_quad = VirtualRegisterId(0);
        let src_splat = VirtualRegisterId(1);
        let dst_ext = VirtualRegisterId(2);
        let q0 = VirtualRegisterId(3);
        let q1 = VirtualRegisterId(4);
        let q2 = VirtualRegisterId(5);
        let q3 = VirtualRegisterId(6);
        let sp = VirtualRegisterId(7);
        let lp_q = VirtualRegisterId(8);
        let lp_s = VirtualRegisterId(9);

        let slot_q = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        };
        let slot_s = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(2).unwrap(),
            place: semantic_vocabulary::PlaceId::new(2).unwrap(),
        };
        let gpr = fa_row.operands[0].class;
        let mut vregs: Vec<VirtualRegister> = [src_quad, src_splat, dst_ext]
            .into_iter()
            .enumerate()
            .map(|(i, id)| VirtualRegister {
                id,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(i as u64 + 1).unwrap(),
                    parameter_index: i,
                },
                definition_site: None,
                entry_fixed_view: None,
            })
            .collect();
        for (vid, iid) in [
            (q0, 0),
            (q1, 1),
            (q2, 2),
            (q3, 3),
            (sp, 4),
            (lp_q, 5),
            (lp_s, 10),
        ] {
            vregs.push(VirtualRegister {
                id: vid,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(iid),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }

        let mk = |id,
                  kind,
                  constraint,
                  row: &RegisterInstructionConstraint,
                  ops: &[VirtualRegisterId]| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint,
                operands: ops
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| op_from(row, i, v))
                    .collect(),
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        let insts = vec![
            mk(
                0,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                load32_key,
                load32_row,
                &[src_quad, q0],
            ),
            mk(
                1,
                SelectedInstructionKind::Load32 { byte_offset: 4 },
                load32_key,
                load32_row,
                &[src_quad, q1],
            ),
            mk(
                2,
                SelectedInstructionKind::Load32 { byte_offset: 8 },
                load32_key,
                load32_row,
                &[src_quad, q2],
            ),
            mk(
                3,
                SelectedInstructionKind::Load32 { byte_offset: 12 },
                load32_key,
                load32_row,
                &[src_quad, q3],
            ),
            mk(
                4,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                load32_key,
                load32_row,
                &[src_splat, sp],
            ),
            mk(
                5,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_q),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[lp_q],
            ),
            mk(
                6,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_q, q0],
            ),
            mk(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 4,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_q, q1],
            ),
            mk(
                8,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_q, q2],
            ),
            mk(
                9,
                SelectedInstructionKind::Store {
                    byte_offset: 12,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_q, q3],
            ),
            mk(
                10,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_s),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[lp_s],
            ),
            mk(
                11,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_s, sp],
            ),
            mk(
                12,
                SelectedInstructionKind::Store {
                    byte_offset: 4,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_s, sp],
            ),
            mk(
                13,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_s, sp],
            ),
            mk(
                14,
                SelectedInstructionKind::Store {
                    byte_offset: 12,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_s, sp],
            ),
            mk(
                15,
                SelectedInstructionKind::PackedMulF32x4,
                pack_mul_key,
                pack_mul_row,
                &[lp_q, lp_s, dst_ext],
            ),
        ];
        let mut func = base_function(
            vec![
                SelectedLocalStorageSlot {
                    id: slot_q,
                    byte_size: 16,
                    alignment: 16,
                },
                SelectedLocalStorageSlot {
                    id: slot_s,
                    byte_size: 16,
                    alignment: 16,
                },
            ],
            vregs,
            insts,
            SelectedInstructionId(16),
            ret_key,
        );
        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            kinds.contains(&SelectedInstructionKind::PackedLoad128 { byte_offset: 0 }),
            "{target:?}: expected 4x Load32 to coalesce into PackedLoad128: kinds={kinds:?}"
        );
        assert!(
            kinds.contains(&SelectedInstructionKind::PackedBroadcastGpr {
                lane_bytes: 4,
                half_width: false,
            }),
            "{target:?}: expected 4-lane splat to promote to PackedBroadcastGpr(4): kinds={kinds:?}"
        );
        assert!(
            !kinds.contains(&SelectedInstructionKind::PackedTblU8x16Reg),
            "{target:?}: expected 4-lane splat not to emit PackedTblU8x16Reg: kinds={kinds:?}"
        );
        let load32_count = kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::Load32 { .. }))
            .count();
        assert_eq!(
            load32_count, 1,
            "{target:?}: expected only the single splatted scalar Load32 to remain: kinds={kinds:?}"
        );
        assert!(
            !kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::Store { .. })),
            "{target:?}: expected all dead local Store instructions to be eliminated: kinds={kinds:?}"
        );
    }
}

#[test]
fn late_vzeroupper_placement_inserts_before_calls_and_returns_only_for_vector256() {
    use selected_instructions::{SelectedCallTarget, SelectedSuccessor, SelectedSuccessorRole};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let load256_key = keys.packed_load_256.expect("x86-64 packed_load_256");
    let store256_key = keys.packed_store_256.expect("x86-64 packed_store_256");
    let add256_key = keys
        .packed_add_f32x8_reg
        .expect("x86-64 packed_add_f32x8_reg");
    let load128_key = keys.packed_load_128.expect("x86-64 packed_load_128");
    let store128_key = keys.packed_store_128.expect("x86-64 packed_store_128");
    let vzeroupper_key = keys.vzeroupper.expect("x86-64 vzeroupper");
    let call_key = keys.call_unit[0];
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let add256_row = env.constraint(add256_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let vzeroupper_row = env.constraint(vzeroupper_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let call_row = env.constraint(call_key).unwrap();

    let gpr_class = load256_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;
    let vec128_class = load128_row.operands[1].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let callee = SelectedCallTarget::Machine(MachineId::new(2).unwrap());

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              key: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: ops
                .iter()
                .enumerate()
                .map(|(i, &v)| op_from(row, i, v))
                .collect(),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };

    // 1. VECTOR256-using function with:
    //    - Block 0 (loop body): PackedLoad256 -> PackedAddF32x8Reg -> PackedStore256 -> Jump Block 1
    //    - Block 1 (exit): CallUnit -> ReturnUnit
    let ptr = VirtualRegisterId(0);
    let v_a = VirtualRegisterId(1);
    let v_sum = VirtualRegisterId(2);
    let vregs256 = vec![
        VirtualRegister {
            id: ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_a,
            class: vec256_class,
            scalar_type: u128_ty,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_sum,
            class: vec256_class,
            scalar_type: u128_ty,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func256 = base_function(vec![], vregs256, vec![], SelectedInstructionId(10), ret_key);
    func256.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk(
                    0,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    load256_key,
                    load256_row,
                    &[ptr, v_a],
                ),
                mk(
                    1,
                    SelectedInstructionKind::PackedAddF32x8Reg,
                    add256_key,
                    add256_row,
                    &[v_a, v_a, v_sum],
                ),
                mk(
                    2,
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    store256_key,
                    store256_row,
                    &[ptr, v_sum],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: br_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(0),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(1).unwrap(),
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(2).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk(
                4,
                SelectedInstructionKind::CallUnit { target: callee },
                call_key,
                call_row,
                &[],
            )],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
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
    .into();

    promote_and_simplify(std::slice::from_mut(&mut func256), &env).unwrap();

    // Loop body block 0 must contain ZERO VZeroUpper instructions.
    assert!(
        !func256.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::VZeroUpper),
        "loop body must not contain VZeroUpper: {:?}",
        func256.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect::<Vec<_>>()
    );

    // Exit block 1 has an internal direct CallUnit (no VZeroUpper needed before
    // internal Omega-to-Omega calls) followed by VZeroUpper before Return (since
    // standalone `promote_and_simplify` has no execution roots and treats the
    // function as potentially foreign-returning).
    let b1_kinds: Vec<_> = func256.blocks[1]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert_eq!(
        b1_kinds,
        vec![
            SelectedInstructionKind::CallUnit { target: callee },
            SelectedInstructionKind::VZeroUpper,
        ]
    );
    for inst in &func256.blocks[1].instructions {
        if inst.kind == SelectedInstructionKind::VZeroUpper {
            assert_eq!(inst.constraint, vzeroupper_key);
            assert_eq!(inst.clobbers, vzeroupper_row.clobbers);
            for index in 0..32 {
                let model = env.physical().model();
                let vector = model.view_named(&format!("zmm{index}")).unwrap();
                for (lane, unit) in vector.units.iter().enumerate() {
                    assert_eq!(inst.clobbers.contains(unit), index < 16 && lane > 0);
                }
            }
        }
    }

    // 1b. Indirect Callable call in a VECTOR256 function DOES get VZeroUpper before it.
    let indirect_callee = SelectedCallTarget::Callable {
        contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
    };
    let mut func_indirect = func256.clone();
    func_indirect.blocks[1].instructions = vec![mk(
        4,
        SelectedInstructionKind::CallUnit {
            target: indirect_callee,
        },
        call_key,
        call_row,
        &[],
    )];
    promote_and_simplify(std::slice::from_mut(&mut func_indirect), &env).unwrap();
    let b1_indirect_kinds: Vec<_> = func_indirect.blocks[1]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert_eq!(
        b1_indirect_kinds,
        vec![
            SelectedInstructionKind::VZeroUpper,
            SelectedInstructionKind::CallUnit {
                target: indirect_callee,
            },
            SelectedInstructionKind::VZeroUpper,
        ]
    );

    // 2. VECTOR128-only function with CallUnit and Return must receive ZERO VZeroUpper instructions.
    let v128 = VirtualRegisterId(1);
    let vregs128 = vec![
        VirtualRegister {
            id: ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v128,
            class: vec128_class,
            scalar_type: u128_ty,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func128 = base_function(
        vec![],
        vregs128,
        vec![
            mk(
                0,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                load128_row,
                &[ptr, v128],
            ),
            mk(
                1,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                store128_row,
                &[ptr, v128],
            ),
            mk(
                2,
                SelectedInstructionKind::CallUnit { target: callee },
                call_key,
                call_row,
                &[],
            ),
        ],
        SelectedInstructionId(3),
        ret_key,
    );
    promote_and_simplify(std::slice::from_mut(&mut func128), &env).unwrap();
    assert!(
        !func128
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .any(|i| i.kind == SelectedInstructionKind::VZeroUpper),
        "VECTOR128-only function must not receive VZeroUpper"
    );
}

#[test]
fn late_vzeroupper_preserves_normalized_foreign_call_floating_control_envelope_and_skips_barriers()
{
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape};
    use operation_evidence::provenance::EffectLink;
    use semantic_vocabulary::OperationId;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let copy_key = keys.copy_i64;
    let copy_row = env.constraint(copy_key).unwrap();
    let zero_key = keys.zero_bytes.unwrap();
    let zero_row = env.constraint(zero_key).unwrap();
    let fence_key = keys.atomic_fence.unwrap();
    let fence_row = env.constraint(fence_key).unwrap();
    let ret_key = keys.return_unit;
    let gpr_class = copy_row.operands[0].class;

    let result_shape = ValueShape::integer(8, 8);
    let boundary_entry_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        CallingPolicy::MicrosoftX64,
        &CallSignature {
            parameters: Vec::new(),
            result: Some(result_shape),
        },
    )
    .unwrap()
    .plan()
    .clone();

    let foreign_operation = OperationId::new(16).unwrap();
    let result_value = ValueId::new(18).unwrap();
    let control_slot = LocalStorageSlotId::Boundary {
        operation: foreign_operation,
    };

    let buffer_ptr = VirtualRegisterId(0);
    let buffer_len = VirtualRegisterId(1);
    let zero_scratch = VirtualRegisterId(2);
    let call_raw_result = VirtualRegisterId(3);
    let copied_result = VirtualRegisterId(4);
    let normalized_result = VirtualRegisterId(5);

    let vregs = vec![
        VirtualRegister {
            id: buffer_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: buffer_len,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: zero_scratch,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: call_raw_result,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(3),
                source_value: result_value,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: copied_result,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(4),
                source_value: result_value,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: normalized_result,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(6),
                source_value: result_value,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mut op_provenance = SelectedInstructionProvenance::default();
    op_provenance.operations.push(foreign_operation);
    let mut value_only_provenance = SelectedInstructionProvenance::default();
    value_only_provenance.values.push(result_value);
    let mut op_and_value_provenance = SelectedInstructionProvenance::default();
    op_and_value_provenance.operations.push(foreign_operation);
    op_and_value_provenance.values.push(result_value);

    let instructions = vec![
        // ZeroBytes dirties YMM on x86-64 AVX2, activating module late VZeroUpper.
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::ZeroBytes,
            constraint: zero_key,
            operands: vec![
                op_from(zero_row, 0, buffer_ptr),
                op_from(zero_row, 1, buffer_len),
                op_from(zero_row, 2, zero_scratch),
            ],
            implicit_uses: zero_row.implicit_uses.clone(),
            implicit_defs: zero_row.implicit_defs.clone(),
            clobbers: zero_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        // Non-call barrier: must NOT receive a bogus VZeroUpper before it.
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::AtomicFence,
            constraint: fence_key,
            operands: Vec::new(),
            implicit_uses: fence_row.implicit_uses.clone(),
            implicit_defs: fence_row.implicit_defs.clone(),
            clobbers: fence_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        // Floating-control save + normalized foreign call + copy + restore + normalization.
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::SaveFloatingControl { slot: control_slot },
            constraint: ret_key,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: op_provenance.clone(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::NormalizedForeignCall {
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                ordinal: 0,
            },
            constraint: ret_key,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: call_raw_result,
                access: RegisterOperandAccess::Def,
                class: gpr_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: op_and_value_provenance.clone(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::CopyI64,
            constraint: copy_key,
            operands: vec![
                op_from(copy_row, 0, call_raw_result),
                op_from(copy_row, 1, copied_result),
            ],
            implicit_uses: copy_row.implicit_uses.clone(),
            implicit_defs: copy_row.implicit_defs.clone(),
            clobbers: copy_row.clobbers.clone(),
            provenance: value_only_provenance,
        },
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::RestoreFloatingControl { slot: control_slot },
            constraint: ret_key,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: op_provenance,
        },
        SelectedInstruction {
            id: SelectedInstructionId(6),
            kind: SelectedInstructionKind::CopyI64,
            constraint: copy_key,
            operands: vec![
                op_from(copy_row, 0, copied_result),
                op_from(copy_row, 1, normalized_result),
            ],
            implicit_uses: copy_row.implicit_uses.clone(),
            implicit_defs: copy_row.implicit_defs.clone(),
            clobbers: copy_row.clobbers.clone(),
            provenance: op_and_value_provenance,
        },
    ];

    let mut function = base_function(
        vec![SelectedLocalStorageSlot {
            id: control_slot,
            byte_size: 8,
            alignment: 8,
        }],
        vregs,
        instructions,
        SelectedInstructionId(7),
        ret_key,
    );
    Arc::make_mut(&mut function.contracts)
        .normalized_foreign_calls
        .push(selected_instructions::SelectedNormalizedForeignCall {
            transport: Default::default(),
            instruction: SelectedInstructionId(3),
            invocation_site: semantic_vocabulary::InvocationSite::Operation(foreign_operation),
            call: target_vocabulary::LegalizedNormalizedForeignCall {
                suspension_crossing: None,
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                provider_execution:
                    target_vocabulary::ProviderExecutionBinding::from_execution_record(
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
                        locator: target::normalize_foreign_locator(
                            target::ForeignLocatorCandidate::PeByName {
                                library: b"kernel32.dll".to_vec(),
                                export: b"CreateFileW".to_vec(),
                            },
                            target::TargetProfile::WindowsX64,
                        )
                        .unwrap(),
                        receipt: [0u8; 32],
                        requirement_identity: "CreateFileW".to_string(),
                    },
                },
                scalar_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                structural_indices: Vec::new(),
                descriptor_input: None,
                result: target_vocabulary::TargetBoundaryResult::Scalar(
                    target_vocabulary::TargetUnitScalarHomeRequirement {
                        defining_operation: foreign_operation,
                        source_value: result_value,
                        scalar_type: i64_ty(),
                        shape: result_shape,
                    },
                ),
                callbacks: Vec::new(),
            },
            effect: EffectLink {
                input: 1,
                output: 2,
            },
            ownership: Vec::new(),
        });

    // Exercise the same foreign boundary in a mixed module. The clean
    // sibling must never inherit another function's dirty upper lanes.
    let mut clean = base_function(
        Vec::new(),
        Vec::new(),
        Vec::new(),
        SelectedInstructionId(0),
        keys.return_unit,
    );
    clean.machine = MachineId::new(2).unwrap();
    let contracts = crate::machine_fixture::program_contracts(
        env.target(),
        function.machine,
        vec![function.machine, clean.machine],
        CallingPolicy::native_for_target(env.target()),
    );
    let input = [clean, function];
    let mut scalar = input.clone();
    promote_and_simplify_with_contracts(&mut scalar, &env, Some(&contracts)).unwrap();
    assert!(
        scalar[1]
            .instructions()
            .any(|row| row.kind == SelectedInstructionKind::ZeroBytes)
    );
    assert!(scalar.iter().all(|body| {
        body.instructions()
            .all(|row| row.kind != SelectedInstructionKind::VZeroUpper)
    }));

    let contracts = contracts.with_x86_deployment_features(target::X86FeatureSet::from_feature(
        target::X86TargetFeature::Avx2,
    ));
    let promote = |workers| {
        let mut functions = input.clone();
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| promote_and_simplify_with_contracts(&mut functions, &env, Some(&contracts)))
            .unwrap();
        functions
    };
    let serial = promote(1);
    assert_eq!(serial, promote(16));
    let [clean, function] = serial;
    assert!(clean.instructions().next().is_none());

    let kinds: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|inst| inst.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::VectorZeroBytes,
            SelectedInstructionKind::AtomicFence,
            SelectedInstructionKind::VZeroUpper,
            SelectedInstructionKind::SaveFloatingControl { slot: control_slot },
            SelectedInstructionKind::NormalizedForeignCall {
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                ordinal: 0,
            },
            SelectedInstructionKind::CopyI64,
            SelectedInstructionKind::RestoreFloatingControl { slot: control_slot },
            SelectedInstructionKind::CopyI64,
            SelectedInstructionKind::VZeroUpper,
        ]
    );

    let record = &function.normalized_foreign_calls[0];
    let transport = selected_instructions::calls::normalized_foreign::return_transport::resolve(
        &function,
        &function.blocks[0],
        record,
    )
    .expect("return_transport::resolve must succeed after late VZeroUpper insertion");
    assert_eq!(transport.restore_position, Some(6));
    let save_position =
        selected_instructions::calls::normalized_foreign::return_transport::save_position(
            &function,
            &function.blocks[0],
            record,
            transport.call_position,
            Default::default(),
        )
        .expect("return_transport::save_position must succeed after late VZeroUpper insertion");
    assert_eq!(save_position, 3);
}

#[test]
fn scalar_float_promotion_rebinds_gpr_result_origin_to_float_to_bits() {
    use selected_instructions::{IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation};
    use semantic_vocabulary::IeeeFloatFormat;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let float_bin_key = keys.ieee_float_arithmetic.unwrap();
    let float_un_key = keys.ieee_float_unary.unwrap();
    let add_key = keys.add_i64;
    let store_key = keys.store.unwrap();
    let ret_key = keys.return_unit;
    let float_bin_row = env.constraint(float_bin_key).unwrap();
    let float_un_row = env.constraint(float_un_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let gpr_class = float_bin_row.operands[0].class;

    let f32_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let a = VirtualRegisterId(0);
    let b = VirtualRegisterId(1);
    let dst_ptr = VirtualRegisterId(2);
    let sum = VirtualRegisterId(3);
    let root = VirtualRegisterId(4);
    let mixed = VirtualRegisterId(5);

    let vregs = vec![
        VirtualRegister {
            id: a,
            scalar_type: f32_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: b,
            scalar_type: f32_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 1,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 2,
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: sum,
            scalar_type: f32_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(4).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: root,
            scalar_type: f32_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(5).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: mixed,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ValueId::new(6).unwrap(),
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

    let add_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary32,
        operation: IeeeFloatArithmeticOperation::Add,
    };
    let sqrt_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary32,
        operation: IeeeFloatArithmeticOperation::SquareRoot,
    };

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form: add_form },
            float_bin_key,
            float_bin_row,
            &[a, b, sum],
        ),
        mk(
            1,
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form: sqrt_form },
            float_un_key,
            float_un_row,
            &[sum, root],
        ),
        // Consume both `sum` and `root` in GPR so their `Float32ToBits` definitions remain live.
        mk(
            2,
            SelectedInstructionKind::WrappingAddI64,
            add_key,
            add_row,
            &[sum, root, mixed],
        ),
        mk(
            3,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[dst_ptr, mixed],
        ),
    ];

    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(4), ret_key);
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    for target_vreg in [sum, root] {
        let def_inst = func.blocks[0]
            .instructions
            .iter()
            .find(|inst| {
                inst.operands.iter().any(|op| {
                    op.virtual_register == target_vreg && op.access == RegisterOperandAccess::Def
                })
            })
            .expect("live GPR float result must have a defining instruction");
        assert_eq!(
            def_inst.kind,
            SelectedInstructionKind::Float32ToBits,
            "promoted GPR float result must be defined by Float32ToBits"
        );
        let vreg = func
            .virtual_register(target_vreg)
            .expect("live GPR float result must remain in virtual_registers");
        assert!(
            matches!(
                vreg.origin,
                VirtualRegisterOrigin::InstructionResult { instruction, .. }
                    if instruction == def_inst.id
            ),
            "expected vreg {target_vreg:?} origin to be rebound to {:?}, got {:?}",
            def_inst.id,
            vreg.origin
        );
    }
}

#[test]
fn promotes_vec256_chained_ops_and_eliminates_local_slot_round_trips() {
    use register_model::RegisterClassId;
    use semantic_vocabulary::{OperationId, PlaceId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load32_key = keys.packed_load_32_zero_extend.unwrap();
    let store32_key = keys.packed_store_32.unwrap();
    let load256_key = keys.packed_load_256.unwrap();
    let store256_key = keys.packed_store_256.unwrap();
    let splat_key = keys.packed_splat_f32x8_reg.unwrap();
    let mul_key = keys.packed_mul_f32x8_reg.unwrap();
    let fma_key = keys.packed_fma_f32x8_reg.unwrap();
    let hsum_key = keys.packed_hsum_f32x8_to_f32_reg.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load32_row = env.constraint(load32_key).unwrap();
    let store32_row = env.constraint(store32_key).unwrap();
    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let splat_row = env.constraint(splat_key).unwrap();
    let mul_row = env.constraint(mul_key).unwrap();
    let fma_row = env.constraint(fma_key).unwrap();
    let hsum_row = env.constraint(hsum_key).unwrap();

    let gpr_class = fa_row.operands[0].class;
    let vec128_class = load32_row.operands[1].class;
    let vec256_class = load256_row.operands[1].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let u256_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).unwrap());

    let slot_splat = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let slot_mul = LocalStorageSlotId::Structural {
        operation: OperationId::new(2).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };
    let slot_fma = LocalStorageSlotId::Structural {
        operation: OperationId::new(3).unwrap(),
        place: PlaceId::new(3).unwrap(),
    };

    let in_ptr = VirtualRegisterId(0);
    let out_ptr = VirtualRegisterId(1);
    let p_splat = VirtualRegisterId(2);
    let p_mul = VirtualRegisterId(3);
    let p_fma = VirtualRegisterId(4);
    let v_s32 = VirtualRegisterId(5);
    let v_splat = VirtualRegisterId(6);
    let v_l1 = VirtualRegisterId(7);
    let v_mul = VirtualRegisterId(8);
    let v_l2 = VirtualRegisterId(9);
    let v_l3 = VirtualRegisterId(10);
    let v_fma = VirtualRegisterId(11);
    let v_l4 = VirtualRegisterId(12);
    let v_hsum = VirtualRegisterId(13);

    let scratch = |id: VirtualRegisterId,
                   class: RegisterClassId,
                   scalar_type: ScalarType,
                   inst: u32,
                   operand: u16| VirtualRegister {
        id,
        class,
        scalar_type,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(inst),
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    };

    let vregs = vec![
        VirtualRegister {
            id: in_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: out_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        scratch(p_splat, gpr_class, i64_ty(), 0, 0),
        scratch(p_mul, gpr_class, i64_ty(), 1, 0),
        scratch(p_fma, gpr_class, i64_ty(), 2, 0),
        scratch(v_s32, vec128_class, u128_ty, 3, 1),
        scratch(v_splat, vec256_class, u256_ty, 4, 1),
        scratch(v_l1, vec256_class, u256_ty, 6, 1),
        scratch(v_mul, vec256_class, u256_ty, 7, 2),
        scratch(v_l2, vec256_class, u256_ty, 9, 1),
        scratch(v_l3, vec256_class, u256_ty, 10, 1),
        scratch(v_fma, vec256_class, u256_ty, 11, 3),
        scratch(v_l4, vec256_class, u256_ty, 13, 1),
        scratch(v_hsum, vec128_class, u128_ty, 14, 1),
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
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_splat),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[p_splat],
        ),
        mk(
            1,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_mul),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[p_mul],
        ),
        mk(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_fma),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[p_fma],
        ),
        mk(
            3,
            SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 0 },
            load32_key,
            load32_row,
            &[in_ptr, v_s32],
        ),
        mk(
            4,
            SelectedInstructionKind::PackedSplatF32x8Reg,
            splat_key,
            splat_row,
            &[v_s32, v_splat],
        ),
        mk(
            5,
            SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            store256_key,
            store256_row,
            &[p_splat, v_splat],
        ),
        mk(
            6,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[p_splat, v_l1],
        ),
        mk(
            7,
            SelectedInstructionKind::PackedMulF32x8Reg,
            mul_key,
            mul_row,
            &[v_l1, v_l1, v_mul],
        ),
        mk(
            8,
            SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            store256_key,
            store256_row,
            &[p_mul, v_mul],
        ),
        mk(
            9,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[p_mul, v_l2],
        ),
        mk(
            10,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[p_splat, v_l3],
        ),
        mk(
            11,
            SelectedInstructionKind::PackedFmaF32x8Reg,
            fma_key,
            fma_row,
            &[v_l2, v_l3, v_l3, v_fma],
        ),
        mk(
            12,
            SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            store256_key,
            store256_row,
            &[p_fma, v_fma],
        ),
        mk(
            13,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[p_fma, v_l4],
        ),
        mk(
            14,
            SelectedInstructionKind::PackedHsumF32x8ToF32Reg,
            hsum_key,
            hsum_row,
            &[v_l4, v_hsum],
        ),
        mk(
            15,
            SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
            store32_key,
            store32_row,
            &[out_ptr, v_hsum],
        ),
    ];

    let slots = vec![
        SelectedLocalStorageSlot {
            id: slot_splat,
            byte_size: 32,
            alignment: 32,
        },
        SelectedLocalStorageSlot {
            id: slot_mul,
            byte_size: 32,
            alignment: 32,
        },
        SelectedLocalStorageSlot {
            id: slot_fma,
            byte_size: 32,
            alignment: 32,
        },
    ];

    let mut func = base_function(slots, vregs, insts, SelectedInstructionId(16), ret_key);
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<SelectedInstructionKind> =
        func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedStore256 { .. }
                | SelectedInstructionKind::PackedCopy256Reg
        )),
        "expected zero local 256-bit loads/stores/copies, got {kinds:?}"
    );
    assert!(kinds.contains(&SelectedInstructionKind::PackedSplatF32x8Reg));
    assert!(kinds.contains(&SelectedInstructionKind::PackedMulF32x8Reg));
    assert!(kinds.contains(&SelectedInstructionKind::PackedFmaF32x8Reg));
    assert!(kinds.contains(&SelectedInstructionKind::PackedHsumF32x8ToF32Reg));
    assert_eq!(kinds.last(), Some(&SelectedInstructionKind::VZeroUpper));
}

#[test]
fn promotes_vec256_loop_carried_accumulator_with_4x8_byte_copy_backedge() {
    check_wide_accumulator(false, false);
}

#[test]
fn promotes_ymm_and_zmm_loop_accumulators_across_direct_calls() {
    check_wide_accumulator(false, true);
    check_wide_accumulator(true, true);
}

fn check_wide_accumulator(use_zmm: bool, with_call: bool) {
    use register_model::RegisterClassId;
    use selected_instructions::{SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole};
    use semantic_vocabulary::{OperationId, PlaceId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let (width, load_key, store_wide_key, fma_key, load, store, fma) = if use_zmm {
        (
            64,
            keys.packed_load_512.unwrap(),
            keys.packed_store_512.unwrap(),
            keys.packed_fma_f32x16.unwrap(),
            SelectedInstructionKind::PackedLoad512 { byte_offset: 0 },
            SelectedInstructionKind::PackedStore512 { byte_offset: 0 },
            SelectedInstructionKind::PackedFmaF32x16,
        )
    } else {
        (
            32,
            keys.packed_load_256.unwrap(),
            keys.packed_store_256.unwrap(),
            keys.packed_fma_f32x8_reg.unwrap(),
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            SelectedInstructionKind::PackedFmaF32x8Reg,
        )
    };
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let load_row = env.constraint(load_key).unwrap();
    let store_wide_row = env.constraint(store_wide_key).unwrap();
    let fma_row = env.constraint(fma_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = fa_row.operands[0].class;
    let vector_class = load_row.operands[1].class;
    let vector_type =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, width * 8).unwrap());

    let acc_slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(2).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let next_slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };

    let init_ptr = VirtualRegisterId(0);
    let cond = VirtualRegisterId(1);
    let out_ptr = VirtualRegisterId(2);
    let p_acc_entry = VirtualRegisterId(3);
    let v_init = VirtualRegisterId(4);
    let p_acc_body = VirtualRegisterId(5);
    let p_next_body = VirtualRegisterId(6);
    let v_acc = VirtualRegisterId(7);
    let v_next = VirtualRegisterId(8);
    let p_acc_exit = VirtualRegisterId(9);
    let e0 = VirtualRegisterId(10);

    let scratch = |id: VirtualRegisterId,
                   class: RegisterClassId,
                   scalar_type: ScalarType,
                   inst: u32,
                   operand: u16| VirtualRegister {
        id,
        class,
        scalar_type,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(inst),
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    };

    let mut vregs = vec![
        VirtualRegister {
            id: init_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: cond,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: out_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(3).unwrap(),
                parameter_index: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        scratch(p_acc_entry, gpr_class, i64_ty(), 0, 0),
        scratch(v_init, vector_class, vector_type, 1, 1),
        scratch(p_acc_body, gpr_class, i64_ty(), 10, 0),
        scratch(p_next_body, gpr_class, i64_ty(), 11, 0),
        scratch(v_acc, vector_class, vector_type, 12, 1),
        scratch(v_next, vector_class, vector_type, 13, 3),
        scratch(p_acc_exit, gpr_class, i64_ty(), 40, 0),
        scratch(e0, gpr_class, i64_ty(), 41, 1),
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

    let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: jump_key,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: SelectedSuccessor {
            block: SelectedBlockId(target),
            role: SelectedSuccessorRole::Semantic,
            source_target: BlockId::new(src_blk).unwrap(),
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            structural_case: None,
            bindings: vec![],
            structural_bindings: vec![],
            work: vec![],
        },
    };

    let mut backedge = Vec::new();
    if with_call {
        let call_key = keys.call_unit[0];
        backedge.push(mk(
            15,
            SelectedInstructionKind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(2).unwrap(),
                ),
            },
            call_key,
            env.constraint(call_key).unwrap(),
            &[],
        ));
    }
    for index in 0..u32::from(width / 8) {
        let instruction = 16 + index * 2;
        let byte_offset = index * 8;
        let word = VirtualRegisterId(vregs.len() as u32);
        vregs.push(scratch(word, gpr_class, i64_ty(), instruction, 1));
        backedge.push(mk(
            instruction,
            SelectedInstructionKind::Load64 { byte_offset },
            load64_key,
            load64_row,
            &[p_next_body, word],
        ));
        backedge.push(mk(
            instruction + 1,
            SelectedInstructionKind::Store {
                byte_offset,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[p_acc_body, word],
        ));
    }
    let mut func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: acc_slot,
                byte_size: width.into(),
                alignment: width,
            },
            SelectedLocalStorageSlot {
                id: next_slot,
                byte_size: width.into(),
                alignment: width,
            },
        ],
        vregs,
        vec![],
        SelectedInstructionId(99),
        ret_key,
    );
    func.blocks = SelectedBlocks::from(vec![
        // Block 0 (entry): load init -> store acc_slot -> jump header (Block 1)
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(acc_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_acc_entry],
                ),
                mk(1, load, load_key, load_row, &[init_ptr, v_init]),
                mk(
                    2,
                    store,
                    store_wide_key,
                    store_wide_row,
                    &[p_acc_entry, v_init],
                ),
            ],
            terminator: mk_jump(3, 1, 2, 1),
        },
        // Block 1 (loop header): branch cond -> body (Block 2) or exit (Block 3)
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(3).unwrap(),
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(3),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(4).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        // Block 2 (body): fma(acc_slot, acc_slot, acc_slot) -> next_slot,
        //                 qword copy next_slot -> acc_slot, jump header (Block 1)
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![
                mk(
                    10,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(acc_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_acc_body],
                ),
                mk(
                    11,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(next_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_next_body],
                ),
                mk(12, load, load_key, load_row, &[p_acc_body, v_acc]),
                mk(13, fma, fma_key, fma_row, &[v_acc, v_acc, v_acc, v_next]),
                mk(
                    14,
                    store,
                    store_wide_key,
                    store_wide_row,
                    &[p_next_body, v_next],
                ),
            ]
            .into_iter()
            .chain(backedge)
            .collect(),
            terminator: mk_jump(32, 1, 2, 4),
        },
        // Block 3 (exit): read first qword of acc_slot and store to out_ptr
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![
                mk(
                    40,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(acc_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_acc_exit],
                ),
                mk(
                    41,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    load64_row,
                    &[p_acc_exit, e0],
                ),
                mk(
                    42,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[out_ptr, e0],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(43),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(9).unwrap(),
            },
        },
    ]);

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    // Header (Block 1) must receive a wide vector parameter.
    let header_parameters: Vec<_> = func
        .virtual_registers
        .iter()
        .filter(|r| {
            r.class == vector_class
                && r.scalar_type == vector_type
                && matches!(
                    r.origin,
                    VirtualRegisterOrigin::BlockParameter { block, .. }
                        if block == SelectedBlockId(1)
                )
        })
        .collect();
    assert_eq!(
        header_parameters.len(),
        1,
        "expected 1 wide BlockParameter on loop header"
    );

    // The accumulator stays live through the call and the qword copy.
    let body_kinds: Vec<SelectedInstructionKind> =
        func.blocks[2].instructions.iter().map(|i| i.kind).collect();
    assert_eq!(
        body_kinds
            .iter()
            .any(|kind| kind.machine_callee().is_some()),
        with_call
    );
    assert!(
        body_kinds.contains(&fma),
        "body must retain the FMA: {body_kinds:?}"
    );
    assert!(
        !body_kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::PackedLoad512 { .. }
                | SelectedInstructionKind::PackedStore512 { .. }
                | SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedStore256 { .. }
                | SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Store { .. }
        )),
        "expected zero memory ops in promoted loop body, got {body_kinds:?}"
    );

    // Exit block (Block 3) must flush acc_slot via a wide store before its Load64.
    let exit_kinds: Vec<SelectedInstructionKind> =
        func.blocks[3].instructions.iter().map(|i| i.kind).collect();
    let flush_pos = exit_kinds
        .iter()
        .position(|k| *k == store)
        .expect("exit block must flush acc_slot before raw Load64");
    let load_pos = exit_kinds
        .iter()
        .position(|k| {
            matches!(
                k,
                SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::Load64Frame { .. }
            )
        })
        .expect("exit block must keep Load64/Load64Frame");
    assert!(
        flush_pos < load_pos,
        "flush must precede Load64 in exit block"
    );
}

#[test]
fn aarch64_float_bits_stay_float64_while_scalar_ops_bridge_via_packed_gpr_transfers() {
    use selected_instructions::{IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation};
    use semantic_vocabulary::IeeeFloatFormat;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let float_bin_key = keys.ieee_float_arithmetic.unwrap();
    let bits_to_f64_key = keys.bits_to_float64.unwrap();
    let ret_key = keys.return_float.first().copied().unwrap();
    let float_bin_row = env.constraint(float_bin_key).unwrap();
    let bits_to_f64_row = env.constraint(bits_to_f64_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();

    let gpr_class = float_bin_row.operands[0].class;
    let f64_class = bits_to_f64_row.operands[1].class;
    let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);

    let a = VirtualRegisterId(0);
    let b = VirtualRegisterId(1);
    let prod = VirtualRegisterId(2);
    let sum = VirtualRegisterId(3);
    let ret_f64 = VirtualRegisterId(4);

    let mk_param = |id: VirtualRegisterId, idx: usize| VirtualRegister {
        id,
        scalar_type: f64_ty,
        class: gpr_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            parameter_index: idx,
            source_value: ValueId::new((idx as u64) + 1).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_res = |id: VirtualRegisterId, class, inst: u32, sv: u64| VirtualRegister {
        id,
        scalar_type: f64_ty,
        class,
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(inst),
            source_value: ValueId::new(sv).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let vregs = vec![
        mk_param(a, 0),
        mk_param(b, 1),
        mk_res(prod, gpr_class, 0, 3),
        mk_res(sum, gpr_class, 1, 4),
        mk_res(ret_f64, f64_class, 2, 5),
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

    let mul_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary64,
        operation: IeeeFloatArithmeticOperation::Multiply,
    };
    let add_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary64,
        operation: IeeeFloatArithmeticOperation::Add,
    };

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form: mul_form },
            float_bin_key,
            float_bin_row,
            &[a, b, prod],
        ),
        mk(
            1,
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form: add_form },
            float_bin_key,
            float_bin_row,
            &[prod, b, sum],
        ),
        mk(
            2,
            SelectedInstructionKind::BitsToFloat64,
            bits_to_f64_key,
            bits_to_f64_row,
            &[sum, ret_f64],
        ),
    ];

    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(3), ret_key);
    let mut ret_ops = make_test_return_operands(ret_row, ret_f64);
    if let SelectedTerminator::Return { instruction, .. } = &mut func.blocks[0].terminator {
        instruction.kind = SelectedInstructionKind::ReturnScalar;
        instruction.operands = std::mem::take(&mut ret_ops);
        instruction.implicit_uses = ret_row.implicit_uses.clone();
        instruction.implicit_defs = ret_row.implicit_defs.clone();
        instruction.clobbers = ret_row.clobbers.clone();
    }

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<SelectedInstructionKind> =
        func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    let binary_count = kinds
        .iter()
        .filter(|k| matches!(k, SelectedInstructionKind::ScalarFloatBinaryReg { .. }))
        .count();
    assert_eq!(binary_count, 2, "both float ops must promote: {kinds:?}");
    // On AArch64, `ScalarFloatBinaryReg` operates directly on FLOAT64 (`d0..d31`),
    // so GPR bits enter via `BitsToFloat64` with zero `PackedFromGpr64ZeroExtend`/`PackedToGpr64`.
    assert!(
        !kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedToGpr64)),
        "AArch64 ScalarFloatBinaryReg should not round-trip through PackedToGpr64: {kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::BitsToFloat64),
        "BitsToFloat64 must stay on FLOAT64: {kinds:?}"
    );
    for inst in &func.blocks[0].instructions {
        for op in &inst.operands {
            let vr_class = func
                .virtual_registers
                .iter()
                .find(|v| v.id == op.virtual_register)
                .unwrap()
                .class;
            assert_eq!(
                op.class, vr_class,
                "operand/vreg class mismatch on {:?}: op={:?}, vreg={:?}",
                inst.kind, op.class, vr_class
            );
        }
    }
}

#[test]
fn aarch64_scalar_f64_loop_promotes_to_neon_hoists_constants_and_lowers_constant_codec_store() {
    use super::{ValueBinding, ValueDefinitionSite};
    use selected_instructions::{
        IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, SelectedInstructionProvenanceData,
        SelectedLocalStorageSlot, SelectedSuccessor, SelectedSuccessorRole, SelectedValueBinding,
        SelectedValueTransport,
    };
    use semantic_vocabulary::{IeeeFloatFormat, OperationId, PlaceId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let mat_key = keys.materialize_i64;
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let fa_key = keys.frame_address.unwrap();
    let store_encoded_key = keys.store_encoded_scalar.unwrap();
    let float_bin_key = keys.ieee_float_arithmetic.unwrap();
    let cmp0_key = keys.compare_i64_zero;
    let br_nz_key = keys.conditional_branch;
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;

    let mat_row = env.constraint(mat_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    let store_encoded_row = env.constraint(store_encoded_key).unwrap();
    let float_bin_row = env.constraint(float_bin_key).unwrap();
    let cmp0_row = env.constraint(cmp0_key).unwrap();
    let br_nz_row = env.constraint(br_nz_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();

    let gpr_class = mat_row.operands[0].class;
    let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);

    let ref_slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(3).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let slots = vec![SelectedLocalStorageSlot {
        id: ref_slot,
        byte_size: 16,
        alignment: 8,
    }];

    let x_ptr = VirtualRegisterId(0);
    let y_ptr = VirtualRegisterId(1);
    let cond = VirtualRegisterId(2);
    let out_ptr = VirtualRegisterId(3);
    let acc_init = VirtualRegisterId(4);
    let acc_param = VirtualRegisterId(5);
    let v_gpr = VirtualRegisterId(6);
    let c_half = VirtualRegisterId(7);
    let prod = VirtualRegisterId(8);
    let next_acc = VirtualRegisterId(9);
    let codec_val = VirtualRegisterId(10);
    let ref_fa = VirtualRegisterId(11);
    let ref_addr = VirtualRegisterId(12);
    let ref_codec = VirtualRegisterId(13);
    let sc0 = VirtualRegisterId(14);
    let sc1 = VirtualRegisterId(15);
    let sc2 = VirtualRegisterId(16);
    let ref_fa_b2 = VirtualRegisterId(17);

    let entry_param = |id, idx, ty, sv| VirtualRegister {
        id,
        scalar_type: ty,
        class: gpr_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            parameter_index: idx,
            source_value: ValueId::new(sv).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let scratch = |id, ty, inst, op| VirtualRegister {
        id,
        scalar_type: ty,
        class: gpr_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(inst),
            operand: op,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let res = |id, ty, inst, sv| VirtualRegister {
        id,
        scalar_type: ty,
        class: gpr_class,
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(inst),
            source_value: ValueId::new(sv).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };

    let vregs = vec![
        entry_param(x_ptr, 0, i64_ty(), 1),
        entry_param(y_ptr, 1, i64_ty(), 2),
        entry_param(cond, 2, i64_ty(), 3),
        entry_param(out_ptr, 3, i64_ty(), 4),
        res(acc_init, f64_ty, 0, 5),
        VirtualRegister {
            id: acc_param,
            scalar_type: f64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: ValueId::new(6).unwrap(),
                block: SelectedBlockId(1),
                parameter_index: 0,
            },
            definition_site: Some(ValueDefinitionSite::BlockParameter {
                block: BlockId::new(2).unwrap(),
                position: 0,
            }),
            entry_fixed_view: None,
        },
        res(v_gpr, f64_ty, 10, 7),
        res(c_half, f64_ty, 11, 8),
        res(prod, f64_ty, 12, 9),
        res(next_acc, f64_ty, 13, 10),
        res(codec_val, i64_ty(), 14, 11),
        scratch(ref_fa, i64_ty(), 20, 0),
        scratch(ref_addr, i64_ty(), 21, 1),
        scratch(ref_codec, i64_ty(), 22, 1),
        scratch(sc0, i64_ty(), 23, 3),
        scratch(sc1, i64_ty(), 23, 4),
        scratch(sc2, i64_ty(), 23, 5),
        scratch(ref_fa_b2, i64_ty(), 15, 0),
    ];

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              ops: &[VirtualRegisterId],
              prov: SelectedInstructionProvenance| SelectedInstruction {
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
        provenance: prov,
    };

    let mul_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary64,
        operation: IeeeFloatArithmeticOperation::Multiply,
    };
    let add_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary64,
        operation: IeeeFloatArithmeticOperation::Add,
    };

    let op_prov = |op_id: u64| {
        SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            operations: vec![OperationId::new(op_id).unwrap()],
            ..Default::default()
        })
    };

    let jump_to =
        |id: u32, target: u32, src_blk: u64, edge: u64, role: SelectedSuccessorRole, bindings| {
            SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(id),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    block: SelectedBlockId(target),
                    role,
                    source_target: BlockId::new(src_blk).unwrap(),
                    psi_edge: Some(EdgeId::new(edge).unwrap()),
                    structural_case: None,
                    bindings,
                    structural_bindings: vec![],
                    work: vec![],
                },
            }
        };

    let binding = |arg, sv| SelectedValueBinding {
        semantic: ValueBinding {
            argument: ValueId::new(sv).unwrap(),
            parameter: ValueId::new(6).unwrap(),
            scalar_type: f64_ty,
        },
        transport: SelectedValueTransport::Registers {
            argument: arg,
            parameter: acc_param,
        },
    };

    let mut func = base_function(slots, vregs, vec![], SelectedInstructionId(99), ret_key);
    func.blocks = vec![
        // Block 0 (entry/preheader): materialize acc_init = 0.0 -> jump header(Block 1)
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![mk(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                mat_key,
                mat_row,
                &[acc_init],
                SelectedInstructionProvenance::default(),
            )],
            terminator: jump_to(
                1,
                1,
                2,
                1,
                SelectedSuccessorRole::Semantic,
                vec![binding(acc_init, 5)],
            ),
        },
        // Block 1 (header): cmp0 cond, cond ? Block 2 : Block 4
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk(
                2,
                SelectedInstructionKind::CompareI64Zero,
                cmp0_key,
                cmp0_row,
                &[cond],
                SelectedInstructionProvenance::default(),
            )],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_nz_key,
                    operands: vec![],
                    implicit_uses: br_nz_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(3).unwrap(),
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(4),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(5).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        // Block 2 (body + EdgeTransfer): load x[i] (with operation provenance), multiply 0.5,
        // add acc, store (y_ptr, 0x208) into StructuralBlockParameter slot, jump Block 3.
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::EdgeTransfer {
                edge: EdgeId::new(4).unwrap(),
                target: BlockId::new(4).unwrap(),
            },
            instructions: vec![
                mk(
                    10,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    load64_row,
                    &[x_ptr, v_gpr],
                    op_prov(10),
                ),
                mk(
                    11,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0x3fe0_0000_0000_0000),
                    },
                    mat_key,
                    mat_row,
                    &[c_half],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    12,
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form: mul_form },
                    float_bin_key,
                    float_bin_row,
                    &[v_gpr, c_half, prod],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    13,
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form: add_form },
                    float_bin_key,
                    float_bin_row,
                    &[prod, acc_param, next_acc],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    14,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0x208),
                    },
                    mat_key,
                    mat_row,
                    &[codec_val],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    15,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(ref_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[ref_fa_b2],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    16,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[ref_fa_b2, y_ptr],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    17,
                    SelectedInstructionKind::Store {
                        byte_offset: 8,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[ref_fa_b2, codec_val],
                    SelectedInstructionProvenance::default(),
                ),
            ],
            terminator: jump_to(
                18,
                3,
                4,
                4,
                SelectedSuccessorRole::EdgeTransferContinuation,
                vec![],
            ),
        },
        // Block 3 (body store): load (addr, codec) from StructuralBlockParameter slot,
        // execute StoreEncodedScalar, loop back to Block 1.
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![
                mk(
                    20,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(ref_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[ref_fa],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    21,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    load64_row,
                    &[ref_fa, ref_addr],
                    op_prov(21),
                ),
                mk(
                    22,
                    SelectedInstructionKind::Load64 { byte_offset: 8 },
                    load64_key,
                    load64_row,
                    &[ref_fa, ref_codec],
                    op_prov(22),
                ),
                mk(
                    23,
                    SelectedInstructionKind::StoreEncodedScalar,
                    store_encoded_key,
                    store_encoded_row,
                    &[ref_addr, ref_codec, next_acc, sc0, sc1, sc2],
                    op_prov(23),
                ),
            ],
            terminator: jump_to(
                24,
                1,
                2,
                5,
                SelectedSuccessorRole::Semantic,
                vec![binding(next_acc, 10)],
            ),
        },
        // Block 4 (exit): store final acc_param and return
        SelectedBlock {
            id: SelectedBlockId(4),
            origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
            instructions: vec![mk(
                30,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                env.constraint(keys.store.unwrap()).unwrap(),
                &[out_ptr, acc_param],
                SelectedInstructionProvenance::default(),
            )],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(31),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: ret_row.implicit_uses.clone(),
                    implicit_defs: ret_row.implicit_defs.clone(),
                    clobbers: ret_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(9).unwrap(),
            },
        },
    ]
    .into();

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    // 1. Preheader (Block 0) must receive hoisted `0.5` MaterializeI64 + BitsToFloat64 (FLOAT64 on AArch64).
    let preheader_kinds: Vec<SelectedInstructionKind> =
        func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        preheader_kinds.contains(&SelectedInstructionKind::BitsToFloat64),
        "expected BitsToFloat64 hoisted to preheader: {preheader_kinds:?}"
    );
    assert!(
        func.blocks[0].instructions.iter().any(|i| matches!(
            i.kind,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x3fe0_0000_0000_0000)
            }
        )),
        "expected 0.5 constant hoisted to preheader: {preheader_kinds:?}"
    );

    // 2. Loop body (Blocks 2 & 3) must use PackedLoad64ZeroExtend + Vector128ToFloat64 +
    //    ScalarFloatBinaryReg + Float64ToVector128 + PackedStore64,
    //    with zero StoreEncodedScalar and zero PackedToGpr64 in the loop body!
    let body2_kinds: Vec<SelectedInstructionKind> =
        func.blocks[2].instructions.iter().map(|i| i.kind).collect();
    let body3_kinds: Vec<SelectedInstructionKind> =
        func.blocks[3].instructions.iter().map(|i| i.kind).collect();
    assert!(
        body2_kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedLoad64ZeroExtend { .. })),
        "expected PackedLoad64ZeroExtend for x[i] in block 2: {body2_kinds:?}"
    );
    assert!(
        body2_kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::Vector128ToFloat64)),
        "expected Vector128ToFloat64 bridge in block 2: {body2_kinds:?}"
    );
    assert!(
        body3_kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::Float64ToVector128)),
        "expected Float64ToVector128 bridge in block 3: {body3_kinds:?}"
    );
    assert!(
        body3_kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedStore64 { .. })),
        "expected StoreEncodedScalar(0x208) lowered to PackedStore64 in block 3: {body3_kinds:?}"
    );
    assert!(
        !body2_kinds
            .iter()
            .chain(body3_kinds.iter())
            .any(|k| matches!(
                k,
                SelectedInstructionKind::StoreEncodedScalar
                    | SelectedInstructionKind::PackedToGpr64
            )),
        "loop body must contain neither StoreEncodedScalar nor PackedToGpr64: b2={body2_kinds:?}, b3={body3_kinds:?}"
    );
    assert!(
        !body2_kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::Store64 { .. } | SelectedInstructionKind::Store { .. }
        )),
        "dead StructuralBlockParameter stores must be eliminated in block 2: {body2_kinds:?}"
    );
    for block in &func.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                let vr_class = func
                    .virtual_registers
                    .iter()
                    .find(|v| v.id == op.virtual_register)
                    .unwrap()
                    .class;
                assert_eq!(
                    op.class, vr_class,
                    "operand/vreg class mismatch in block {:?} on {:?}: op={:?}, vreg={:?}",
                    block.id, inst.kind, op.class, vr_class
                );
            }
        }
    }
}

#[test]
fn promotes_local_gpr_splat_for_1_2_4_8_byte_lanes_to_packed_broadcast_gpr() {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let frame_key = keys.frame_address.unwrap();
        let store_key = keys.store.unwrap();
        let add_key = keys.packed_add_i16x8.unwrap();
        let ret_key = keys.return_unit;
        let frame_row = env.constraint(frame_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let add_row = env.constraint(add_key).unwrap();
        let gpr_class = frame_row.operands[0].class;

        let mk = |id,
                  kind,
                  constraint,
                  row: &RegisterInstructionConstraint,
                  ops: &[VirtualRegisterId]| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint,
                operands: ops
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| op_from(row, i, v))
                    .collect(),
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        for lane_bytes in [1u8, 2, 4, 8] {
            let scalar_in = VirtualRegisterId(0);
            let other_ptr = VirtualRegisterId(1);
            let out_ptr = VirtualRegisterId(2);
            let slot_ptr = VirtualRegisterId(3);
            let slot = LocalStorageSlotId::Structural {
                operation: semantic_vocabulary::OperationId::new(1).unwrap(),
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            };

            let mut vregs: Vec<VirtualRegister> = [scalar_in, other_ptr, out_ptr]
                .into_iter()
                .enumerate()
                .map(|(i, id)| VirtualRegister {
                    id,
                    scalar_type: i64_ty(),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(i as u64 + 1).unwrap(),
                        parameter_index: i,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                })
                .collect();
            vregs.push(VirtualRegister {
                id: slot_ptr,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });

            let mut insts = vec![mk(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[slot_ptr],
            )];
            let mut next_id = 1u32;
            let count = 16 / u32::from(lane_bytes);
            for lane in 0..count {
                insts.push(mk(
                    next_id,
                    SelectedInstructionKind::Store {
                        byte_offset: lane * u32::from(lane_bytes),
                        byte_size: lane_bytes,
                    },
                    store_key,
                    store_row,
                    &[slot_ptr, scalar_in],
                ));
                next_id += 1;
            }
            insts.push(mk(
                next_id,
                SelectedInstructionKind::PackedAddI16x8,
                add_key,
                add_row,
                &[slot_ptr, other_ptr, out_ptr],
            ));
            next_id += 1;

            let mut func = base_function(
                vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 16,
                    alignment: 16,
                }],
                vregs,
                insts,
                SelectedInstructionId(next_id),
                ret_key,
            );
            promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

            let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
            assert!(
                kinds.contains(&SelectedInstructionKind::PackedBroadcastGpr {
                    lane_bytes,
                    half_width: false,
                }),
                "{target:?} lane_bytes={lane_bytes}: expected PackedBroadcastGpr({lane_bytes}): kinds={kinds:?}"
            );
            assert!(
                !kinds
                    .iter()
                    .any(|k| matches!(k, SelectedInstructionKind::Store { .. })),
                "{target:?} lane_bytes={lane_bytes}: expected all local Store instructions eliminated: kinds={kinds:?}"
            );
        }
    }
}

#[test]
fn coalesces_gpr_splat_external_store_pair_to_broadcast_and_packed_store128() {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let frame_key = keys.frame_address.unwrap();
        let load64_key = keys.load64.unwrap();
        let store_key = keys.store.unwrap();
        let ret_key = keys.return_unit;
        let frame_row = env.constraint(frame_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let gpr_class = frame_row.operands[0].class;
        let mk = |id: u32,
                  kind: SelectedInstructionKind,
                  constraint: RegisterConstraintKey,
                  row: &register_model::RegisterInstructionConstraint,
                  ops: &[VirtualRegisterId]| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint,
                operands: ops
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| op_from(row, i, v))
                    .collect(),
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        for lane_bytes in [1u8, 2u8, 4u8, 8u8] {
            let scalar_in = VirtualRegisterId(0);
            let out_ptr = VirtualRegisterId(1);
            let slot_ptr = VirtualRegisterId(2);
            let lo_val = VirtualRegisterId(3);
            let hi_val = VirtualRegisterId(4);
            let slot = LocalStorageSlotId::Structural {
                operation: semantic_vocabulary::OperationId::new(1).unwrap(),
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            };

            let mut vregs: Vec<VirtualRegister> = [scalar_in, out_ptr]
                .into_iter()
                .enumerate()
                .map(|(i, id)| VirtualRegister {
                    id,
                    scalar_type: i64_ty(),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(i as u64 + 1).unwrap(),
                        parameter_index: i,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                })
                .collect();

            let mut insts = vec![mk(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[slot_ptr],
            )];
            vregs.push(VirtualRegister {
                id: slot_ptr,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            let mut next_id = 1u32;
            let count = 16 / u32::from(lane_bytes);
            for lane in 0..count {
                insts.push(mk(
                    next_id,
                    SelectedInstructionKind::Store {
                        byte_offset: lane * u32::from(lane_bytes),
                        byte_size: lane_bytes,
                    },
                    store_key,
                    store_row,
                    &[slot_ptr, scalar_in],
                ));
                next_id += 1;
            }
            let load_lo_id = SelectedInstructionId(next_id);
            insts.push(mk(
                next_id,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[slot_ptr, lo_val],
            ));
            next_id += 1;
            insts.push(mk(
                next_id,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[out_ptr, lo_val],
            ));
            next_id += 1;
            let load_hi_id = SelectedInstructionId(next_id);
            insts.push(mk(
                next_id,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                load64_key,
                load64_row,
                &[slot_ptr, hi_val],
            ));
            next_id += 1;
            insts.push(mk(
                next_id,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[out_ptr, hi_val],
            ));
            next_id += 1;

            vregs.push(VirtualRegister {
                id: lo_val,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: load_lo_id,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            vregs.push(VirtualRegister {
                id: hi_val,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: load_hi_id,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            });

            let mut func = base_function(
                vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 16,
                    alignment: 16,
                }],
                vregs,
                insts,
                SelectedInstructionId(next_id),
                ret_key,
            );
            promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

            let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
            assert!(
                kinds.contains(&SelectedInstructionKind::PackedBroadcastGpr {
                    lane_bytes,
                    half_width: false,
                }),
                "{target:?} lane_bytes={lane_bytes}: expected PackedBroadcastGpr({lane_bytes}): kinds={kinds:?}"
            );
            assert!(
                kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
                "{target:?} lane_bytes={lane_bytes}: expected PackedStore128(0): kinds={kinds:?}"
            );
            assert!(
                !kinds.iter().any(|k| matches!(
                    k,
                    SelectedInstructionKind::Store { .. }
                        | SelectedInstructionKind::Load64 { .. }
                        | SelectedInstructionKind::FrameAddress { .. }
                )),
                "{target:?} lane_bytes={lane_bytes}: expected all local stores, loads, and frame addresses eliminated: kinds={kinds:?}"
            );
            assert!(
                func.local_storage_slots.is_empty(),
                "{target:?} lane_bytes={lane_bytes}: expected dead local slot pruned: slots={:?}",
                func.local_storage_slots
            );
        }
    }
}

#[test]
fn prunes_dead_structural_parameter_slot_and_edge_transfer_frame_address() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let frame_key = keys.frame_address.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;
    let frame_row = env.constraint(frame_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let jump_row = env.constraint(jump_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();
    let gpr_class = frame_row.operands[0].class;
    let vec_class = store128_row.operands[1].class;
    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: RegisterConstraintKey,
              row: &register_model::RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: ops
                .iter()
                .enumerate()
                .map(|(i, &v)| op_from(row, i, v))
                .collect(),
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        }
    };

    let param_place = semantic_vocabulary::PlaceId::new(10).unwrap();
    let block_param_place = semantic_vocabulary::PlaceId::new(11).unwrap();
    let block2 = semantic_vocabulary::BlockId::new(2).unwrap();
    let edge1 = semantic_vocabulary::EdgeId::new(1).unwrap();
    let param_slot = LocalStorageSlotId::StructuralParameter { place: param_place };
    let block_param_slot = LocalStorageSlotId::StructuralBlockParameter {
        block: block2,
        place: block_param_place,
    };

    let vec_in = VirtualRegisterId(0);
    let param_ptr = VirtualRegisterId(1);

    let vregs = vec![
        VirtualRegister {
            id: vec_in,
            scalar_type: packed_vector_scalar_type(),
            class: vec_class,
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: param_place,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: param_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let entry_block = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::EdgeTransfer {
            edge: edge1,
            target: block2,
        },
        instructions: vec![
            mk(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(param_slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[param_ptr],
            ),
            mk(
                1,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                store128_row,
                &[param_ptr, vec_in],
            ),
        ],
        terminator: SelectedTerminator::Jump {
            instruction: mk(2, SelectedInstructionKind::Jump, jump_key, jump_row, &[]),
            successor: selected_instructions::SelectedSuccessor {
                block: SelectedBlockId(1),
                psi_edge: Some(edge1),
                source_target: block2,
                role: SelectedSuccessorRole::EdgeTransferContinuation,
                bindings: vec![],
                structural_bindings: vec![selected_instructions::SelectedStructuralBinding {
                    semantic: operation_operands::values::AbstractStructuralBinding {
                        parameter: block_param_place,
                        argument: terminal_psi::StructuralArgument::whole(
                            param_place,
                            terminal_psi::StructuralAccess::SharedBorrow,
                        ),
                    },
                    transport: selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(param_ptr),
                        byte_offset: 0,
                        byte_count: 16,
                        destination: block_param_slot,
                    },
                    source_indices: vec![],
                }],
                structural_case: None,
                work: vec![],
            },
        },
    };
    let exit_block = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(block2),
        instructions: vec![],
        terminator: SelectedTerminator::Return {
            instruction: mk(
                3,
                SelectedInstructionKind::ReturnUnit,
                ret_key,
                ret_row,
                &[],
            ),
            psi_return_edge: semantic_vocabulary::EdgeId::new(2).unwrap(),
        },
    };

    let mut func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: param_slot,
                byte_size: 16,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: block_param_slot,
                byte_size: 16,
                alignment: 16,
            },
        ],
        vregs,
        vec![],
        SelectedInstructionId(4),
        ret_key,
    );
    func.blocks = vec![entry_block, exit_block].into();

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    assert!(
        func.local_storage_slots.is_empty(),
        "expected dead StructuralParameter and StructuralBlockParameter slots pruned: {:?}",
        func.local_storage_slots
    );
    for block in &func.blocks {
        assert!(
            !block
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })),
            "expected dead FrameAddress eliminated in block {:?}: {:?}",
            block.id,
            block.instructions
        );
    }
}

#[test]
fn coalesces_16byte_vector_edge_copy_eliminating_scalar_half_copies_and_keeps_non_vector_struct_scalar()
 {
    use semantic_vocabulary::{EdgeId, OperationId, PlaceId};

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let frame_key = keys.frame_address.unwrap();
        let load64_key = keys.load64.unwrap();
        let store_key = keys.store.unwrap();
        let store128_key = keys.packed_store_128.unwrap();
        let ret_key = keys.return_unit;

        let frame_row = env.constraint(frame_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let store128_row = env.constraint(store128_key).unwrap();
        let ret_row = env.constraint(ret_key).unwrap();

        let gpr_class = frame_row.operands[0].class;
        let vec_class = store128_row.operands[1].class;

        let op1 = OperationId::new(1).unwrap();
        let vec_src_slot = LocalStorageSlotId::StructuralParameter {
            place: PlaceId::new(1).unwrap(),
        };
        let vec_snap_slot = LocalStorageSlotId::EdgeSnapshot {
            edge: EdgeId::new(1).unwrap(),
            binding_index: 0,
        };
        let scalar_src_slot = LocalStorageSlotId::Structural {
            operation: op1,
            place: PlaceId::new(3).unwrap(),
        };
        let scalar_dst_slot = LocalStorageSlotId::Structural {
            operation: op1,
            place: PlaceId::new(4).unwrap(),
        };

        let vec_in = VirtualRegisterId(0);
        let out_vec_ptr = VirtualRegisterId(1);
        let out_scalar_ptr = VirtualRegisterId(2);
        let p_vsrc = VirtualRegisterId(3);
        let p_vsnap = VirtualRegisterId(4);
        let t0 = VirtualRegisterId(5);
        let t1 = VirtualRegisterId(6);
        let t2 = VirtualRegisterId(7);
        let t3 = VirtualRegisterId(8);
        let p_ssrc = VirtualRegisterId(9);
        let p_sdst = VirtualRegisterId(10);
        let s0 = VirtualRegisterId(11);
        let s1 = VirtualRegisterId(12);
        let s2 = VirtualRegisterId(13);
        let s3 = VirtualRegisterId(14);

        let vregs = vec![
            VirtualRegister {
                id: vec_in,
                scalar_type: packed_vector_scalar_type(),
                class: vec_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: out_vec_ptr,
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
                id: out_scalar_ptr,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 2,
                    source_value: ValueId::new(3).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: p_vsrc,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: p_vsnap,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: t0,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(3),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: t1,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(5),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: t2,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(7),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: t3,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(9),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: p_ssrc,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(11),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: p_sdst,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(12),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: s0,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(13),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: s1,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(15),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: s2,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(17),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: s3,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(19),
                    operand: 1,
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
            operands: make_operands(row, ops),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let insts = vec![
            // Vector chain: vec_in -> vec_src_slot -> vec_snap_slot -> out_vec_ptr
            mk(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(vec_src_slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[p_vsrc],
            ),
            mk(
                1,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                store128_row,
                &[p_vsrc, vec_in],
            ),
            mk(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(vec_snap_slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[p_vsnap],
            ),
            mk(
                3,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[p_vsrc, t0],
            ),
            mk(
                4,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[p_vsnap, t0],
            ),
            mk(
                5,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                load64_key,
                load64_row,
                &[p_vsrc, t1],
            ),
            mk(
                6,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[p_vsnap, t1],
            ),
            mk(
                7,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[p_vsnap, t2],
            ),
            mk(
                8,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[out_vec_ptr, t2],
            ),
            mk(
                9,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                load64_key,
                load64_row,
                &[p_vsnap, t3],
            ),
            mk(
                10,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[out_vec_ptr, t3],
            ),
            // Non-vector 16B struct copy: scalar_src_slot -> scalar_dst_slot -> out_scalar_ptr
            mk(
                11,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(scalar_src_slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[p_ssrc],
            ),
            mk(
                12,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(scalar_dst_slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[p_sdst],
            ),
            mk(
                13,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[p_ssrc, s0],
            ),
            mk(
                14,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[p_sdst, s0],
            ),
            mk(
                15,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                load64_key,
                load64_row,
                &[p_ssrc, s1],
            ),
            mk(
                16,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[p_sdst, s1],
            ),
            mk(
                17,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[p_sdst, s2],
            ),
            mk(
                18,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[out_scalar_ptr, s2],
            ),
            mk(
                19,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                load64_key,
                load64_row,
                &[p_sdst, s3],
            ),
            mk(
                20,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[out_scalar_ptr, s3],
            ),
        ];

        let mut func = base_function(
            vec![
                SelectedLocalStorageSlot {
                    id: vec_src_slot,
                    byte_size: 16,
                    alignment: 16,
                },
                SelectedLocalStorageSlot {
                    id: vec_snap_slot,
                    byte_size: 16,
                    alignment: 16,
                },
                SelectedLocalStorageSlot {
                    id: scalar_src_slot,
                    byte_size: 16,
                    alignment: 8,
                },
                SelectedLocalStorageSlot {
                    id: scalar_dst_slot,
                    byte_size: 16,
                    alignment: 8,
                },
            ],
            vregs,
            insts,
            SelectedInstructionId(21),
            ret_key,
        );
        let _ = ret_row;

        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let out_insts = &func.blocks[0].instructions;
        let packed_store_to_out_vec = out_insts.iter().filter(|i| {
            matches!(
                i.kind,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 }
            ) && i.operands[0].virtual_register == out_vec_ptr
        });
        assert_eq!(
            packed_store_to_out_vec.count(),
            1,
            "target {target:?}: expected direct PackedStore128 to out_vec_ptr: {out_insts:?}"
        );
        assert!(
            !out_insts.iter().any(|i| {
                matches!(i.kind, SelectedInstructionKind::Store { byte_size: 8, .. })
                    && i.operands[0].virtual_register == out_vec_ptr
            }),
            "target {target:?}: expected zero scalar 8-byte stores to out_vec_ptr: {out_insts:?}"
        );
        assert!(
            !func
                .local_storage_slots
                .iter()
                .any(|s| s.id == vec_src_slot || s.id == vec_snap_slot),
            "target {target:?}: expected vector temp slots pruned: {:?}",
            func.local_storage_slots
        );
        assert!(
            !out_insts.iter().any(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::PackedStore128 { .. }
                        | SelectedInstructionKind::PackedStore128Pair { .. }
                ) && i.operands[0].virtual_register == out_scalar_ptr
            }),
            "target {target:?}: expected non-vector 16B struct copy not to use vector stores: {out_insts:?}"
        );
        if target.architecture == target::Architecture::Aarch64 {
            let pair_stores_to_out_scalar = out_insts
                .iter()
                .filter(|i| {
                    matches!(
                        i.kind,
                        SelectedInstructionKind::Store64Pair { byte_offset: 0 }
                    ) && i.operands[0].virtual_register == out_scalar_ptr
                })
                .count();
            assert_eq!(
                pair_stores_to_out_scalar, 1,
                "target {target:?}: expected non-vector 16B struct copy to pair into Store64Pair: {out_insts:?}"
            );
        } else {
            let scalar_stores_to_out_scalar = out_insts
                .iter()
                .filter(|i| {
                    matches!(i.kind, SelectedInstructionKind::Store { byte_size: 8, .. })
                        && i.operands[0].virtual_register == out_scalar_ptr
                })
                .count();
            assert_eq!(
                scalar_stores_to_out_scalar, 2,
                "target {target:?}: expected non-vector 16B struct copy to stay scalar: {out_insts:?}"
            );
        }
    }
}

#[test]
fn flushes_pending_vec_write_before_narrow_load_stored_to_packed_loaded_slot() {
    use semantic_vocabulary::{OperationId, PlaceId};

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let frame_key = keys.frame_address.unwrap();
        let load8_key = keys.load8.unwrap();
        let load64_key = keys.load64.unwrap();
        let store_key = keys.store.unwrap();
        let load128_key = keys.packed_load_128.unwrap();
        let store128_key = keys.packed_store_128.unwrap();
        let mat_i64_key = keys.materialize_i64;
        let ret_key = keys.return_unit;

        let frame_row = env.constraint(frame_key).unwrap();
        let load8_row = env.constraint(load8_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let load128_row = env.constraint(load128_key).unwrap();
        let store128_row = env.constraint(store128_key).unwrap();
        let mat_i64_row = env.constraint(mat_i64_key).unwrap();

        let gpr_class = frame_row.operands[0].class;
        let vec_class = store128_row.operands[1].class;

        let op1 = OperationId::new(1).unwrap();
        let src_slot = LocalStorageSlotId::Structural {
            operation: op1,
            place: PlaceId::new(1).unwrap(),
        };
        let dst_slot = LocalStorageSlotId::Structural {
            operation: op1,
            place: PlaceId::new(2).unwrap(),
        };

        let in_ptr = VirtualRegisterId(0);
        let out_ptr = VirtualRegisterId(1);
        let p_src = VirtualRegisterId(2);
        let p_dst = VirtualRegisterId(3);
        let v_in = VirtualRegisterId(4);
        let b0 = VirtualRegisterId(5);
        let w1 = VirtualRegisterId(6);
        let zero = VirtualRegisterId(7);
        let v_out = VirtualRegisterId(8);

        let vregs = vec![
            VirtualRegister {
                id: in_ptr,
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
                id: out_ptr,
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
                id: p_src,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: p_dst,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_in,
                scalar_type: packed_vector_scalar_type(),
                class: vec_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: b0,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(4),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: w1,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(5),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: zero,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(6),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_out,
                scalar_type: packed_vector_scalar_type(),
                class: vec_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(10),
                    operand: 1,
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
            operands: make_operands(row, ops),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        // Deferred PackedStore128 into `src_slot`, followed by a narrow Load8
        // stored into `dst_slot` alongside zeroed padding bytes, then a
        // PackedLoad128 from `dst_slot`. Because `dst_slot` holds mixed
        // VecLaneByte + Const(0) bytes, `resolve_packed_local_slice` falls back
        // to a raw memory load of `dst_slot`; `src_slot` must therefore be
        // flushed before `Load8` so `b0` never reads uninitialized stack memory.
        let insts = vec![
            mk(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(src_slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[p_src],
            ),
            mk(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(dst_slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[p_dst],
            ),
            mk(
                2,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                load128_row,
                &[in_ptr, v_in],
            ),
            mk(
                3,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                store128_row,
                &[p_src, v_in],
            ),
            mk(
                4,
                SelectedInstructionKind::Load8 { byte_offset: 0 },
                load8_key,
                load8_row,
                &[p_src, b0],
            ),
            mk(
                5,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                load64_key,
                load64_row,
                &[p_src, w1],
            ),
            mk(
                6,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                mat_i64_key,
                mat_i64_row,
                &[zero],
            ),
            mk(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[p_dst, zero],
            ),
            mk(
                8,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 1,
                },
                store_key,
                store_row,
                &[p_dst, b0],
            ),
            mk(
                9,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[p_dst, w1],
            ),
            mk(
                10,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                load128_row,
                &[p_dst, v_out],
            ),
            mk(
                11,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                store128_row,
                &[out_ptr, v_out],
            ),
        ];

        let mut func = base_function(
            vec![
                SelectedLocalStorageSlot {
                    id: src_slot,
                    byte_size: 16,
                    alignment: 16,
                },
                SelectedLocalStorageSlot {
                    id: dst_slot,
                    byte_size: 16,
                    alignment: 16,
                },
            ],
            vregs,
            insts,
            SelectedInstructionId(12),
            ret_key,
        );

        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let out_insts = &func.blocks[0].instructions;
        let src_ptrs: HashSet<VirtualRegisterId> = out_insts
            .iter()
            .filter_map(|i| {
                if let SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s),
                    ..
                } = i.kind
                    && s == src_slot
                {
                    Some(i.operands[0].virtual_register)
                } else {
                    None
                }
            })
            .collect();
        let flush_idx = out_insts
            .iter()
            .position(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::PackedStore128Frame {
                        slot: FrameStorageSlotId::Local(s),
                        ..
                    } if s == src_slot
                ) || (matches!(i.kind, SelectedInstructionKind::PackedStore128 { .. })
                    && src_ptrs.contains(&i.operands[0].virtual_register))
            })
            .unwrap_or_else(|| {
                panic!(
                    "target {target:?}: expected pending PackedStore128 to src_slot to be flushed before Load8: {out_insts:?}"
                )
            });
        let load8_idx = out_insts
            .iter()
            .position(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::Load8Frame {
                        slot: FrameStorageSlotId::Local(s),
                        ..
                    } if s == src_slot
                ) || (matches!(i.kind, SelectedInstructionKind::Load8 { .. })
                    && src_ptrs.contains(&i.operands[0].virtual_register))
            })
            .unwrap_or_else(|| {
                panic!("target {target:?}: expected Load8 from src_slot: {out_insts:?}")
            });
        assert!(
            flush_idx < load8_idx,
            "target {target:?}: flush of src_slot (idx {flush_idx}) must precede Load8 (idx {load8_idx}): {out_insts:?}"
        );
    }
}

#[test]
fn flushes_pending_vec_write_before_narrow_load_passed_directly_to_call() {
    use selected_instructions::SelectedCallTarget;
    use semantic_vocabulary::{OperationId, PlaceId};

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let frame_key = keys.frame_address.unwrap();
        let load128_key = keys.packed_load_128.expect("packed_load_128");
        let store128_key = keys.packed_store_128.expect("packed_store_128");
        let load16_key = keys.load16.unwrap();
        let call_key = keys.call_unit[1];
        let ret_key = keys.return_unit;

        let frame_row = env.constraint(frame_key).unwrap();
        let load128_row = env.constraint(load128_key).unwrap();
        let store128_row = env.constraint(store128_key).unwrap();
        let load16_row = env.constraint(load16_key).unwrap();
        let call_row = env.constraint(call_key).unwrap();

        let gpr_class = load16_row.operands[1].class;
        let vec_class = load128_row.operands[1].class;
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };

        let in_ptr = VirtualRegisterId(0);
        let p_slot = VirtualRegisterId(1);
        let v_in = VirtualRegisterId(2);
        let field = VirtualRegisterId(3);

        let vregs = vec![
            VirtualRegister {
                id: in_ptr,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: p_slot,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_in,
                scalar_type: packed_vector_scalar_type(),
                class: vec_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: field,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(3),
                    operand: 1,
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
            operands: make_operands(row, ops),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        // Deferred PackedStore128 into `slot`, followed by Load16 at offset +4
        // passed straight to a call. The call consumes `field`, so the pending
        // vector store must flush BEFORE `Load16` rather than waiting until the
        // call boundary.
        let insts = vec![
            mk(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[p_slot],
            ),
            mk(
                1,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                load128_row,
                &[in_ptr, v_in],
            ),
            mk(
                2,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                store128_row,
                &[p_slot, v_in],
            ),
            mk(
                3,
                SelectedInstructionKind::Load16 { byte_offset: 4 },
                load16_key,
                load16_row,
                &[p_slot, field],
            ),
            mk(
                4,
                SelectedInstructionKind::CallUnit {
                    target: SelectedCallTarget::Machine(MachineId::new(2).unwrap()),
                },
                call_key,
                call_row,
                &[field],
            ),
        ];

        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 16,
            }],
            vregs,
            insts,
            SelectedInstructionId(5),
            ret_key,
        );

        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let out_insts = &func.blocks[0].instructions;
        let slot_ptrs: HashSet<VirtualRegisterId> = out_insts
            .iter()
            .filter_map(|i| {
                if let SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s),
                    ..
                } = i.kind
                    && s == slot
                {
                    Some(i.operands[0].virtual_register)
                } else {
                    None
                }
            })
            .collect();
        let flush_idx = out_insts
            .iter()
            .position(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::PackedStore128Frame {
                        slot: FrameStorageSlotId::Local(s),
                        ..
                    } if s == slot
                ) || (matches!(i.kind, SelectedInstructionKind::PackedStore128 { .. })
                    && slot_ptrs.contains(&i.operands[0].virtual_register))
            })
            .unwrap_or_else(|| {
                panic!(
                    "target {target:?}: expected pending PackedStore128 to slot to flush before Load16: {out_insts:?}"
                )
            });
        let load16_idx = out_insts
            .iter()
            .position(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::Load16Frame {
                        slot: FrameStorageSlotId::Local(s),
                        ..
                    } if s == slot
                ) || (matches!(i.kind, SelectedInstructionKind::Load16 { .. })
                    && slot_ptrs.contains(&i.operands[0].virtual_register))
            })
            .unwrap_or_else(|| {
                panic!("target {target:?}: expected Load16 from slot: {out_insts:?}")
            });
        assert!(
            flush_idx < load16_idx,
            "target {target:?}: flush of slot (idx {flush_idx}) must precede Load16 (idx {load16_idx}): {out_insts:?}"
        );
    }
}

#[test]
fn flushes_pending_vec_write_before_flag_defining_compare_for_branch() {
    use selected_instructions::SelectedSuccessor;
    use semantic_vocabulary::{EdgeId, OperationId, PlaceId};
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let frame_key = keys.frame_address.unwrap();
        let load128_key = keys.packed_load_128.unwrap();
        let store128_key = keys.packed_store_128.unwrap();
        let load64_key = keys.load64.unwrap();
        let call_key = keys.call_unit[1];
        let cmp_key = keys.compare_i64_immediate;
        let br_key = keys.conditional_branch;
        let ret_key = keys.return_unit;
        let frame_row = env.constraint(frame_key).unwrap();
        let load128_row = env.constraint(load128_key).unwrap();
        let store128_row = env.constraint(store128_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let call_row = env.constraint(call_key).unwrap();
        let cmp_row = env.constraint(cmp_key).unwrap();
        let br_row = env.constraint(br_key).unwrap();
        let ret_row = env.constraint(ret_key).unwrap();
        let gpr_class = load64_row.operands[1].class;
        let vec_class = load128_row.operands[1].class;

        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };
        let in_ptr = VirtualRegisterId(0);
        let cmp_val = VirtualRegisterId(1);
        let p_slot = VirtualRegisterId(2);
        let v_in = VirtualRegisterId(3);
        let p_slot_b1 = VirtualRegisterId(4);
        let loaded_b1 = VirtualRegisterId(5);
        let u128_ty = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 128)
                .unwrap(),
        );
        let vregs = vec![
            VirtualRegister {
                id: in_ptr,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: Some(ValueDefinitionSite::FunctionParameter(0)),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: cmp_val,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: Some(ValueDefinitionSite::FunctionParameter(1)),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: p_slot,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_in,
                scalar_type: u128_ty,
                class: vec_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(1),
                    place: PlaceId::new(1).unwrap(),
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: p_slot_b1,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(5),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: loaded_b1,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(6),
                    source_value: ValueId::new(3).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let mk = |id: u32,
                  kind: SelectedInstructionKind,
                  key: RegisterConstraintKey,
                  row: &register_model::RegisterInstructionConstraint,
                  regs: &[VirtualRegisterId]| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: key,
                operands: row
                    .operands
                    .iter()
                    .zip(regs.iter())
                    .map(|(op, &vr)| SelectedOperand {
                        operand: op.operand,
                        virtual_register: vr,
                        class: op.class,
                        access: op.access,
                        fixed_view: op.fixed_view,
                        tied_to: op.tied_to,
                        early_clobber: op.early_clobber,
                    })
                    .collect(),
                implicit_uses: row.implicit_uses.clone(),
                implicit_defs: row.implicit_defs.clone(),
                clobbers: row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 16,
            }],
            vregs,
            Vec::new(),
            SelectedInstructionId(99),
            ret_key,
        );
        // Block 0: deferred PackedStore128 into `slot`, followed by CompareI64Immediate
        // setting condition flags for ConditionalBranchU64LessThan.
        let b0 = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    frame_key,
                    frame_row,
                    &[p_slot],
                ),
                mk(
                    1,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    load128_row,
                    &[in_ptr, v_in],
                ),
                mk(
                    2,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    store128_key,
                    store128_row,
                    &[p_slot, v_in],
                ),
                mk(
                    3,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: semantic_vocabulary::IntegerValue::Unsigned(24),
                    },
                    cmp_key,
                    cmp_row,
                    &[cmp_val],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: mk(
                    4,
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                    br_key,
                    br_row,
                    &[],
                ),
                when_less: SelectedSuccessor {
                    role: SelectedSuccessorRole::OperationContinuation {
                        operation: OperationId::new(1).unwrap(),
                    },
                    psi_edge: None,
                    block: SelectedBlockId(1),
                    source_target: BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_not_less: SelectedSuccessor {
                    role: SelectedSuccessorRole::OperationContinuation {
                        operation: OperationId::new(1).unwrap(),
                    },
                    psi_edge: None,
                    block: SelectedBlockId(2),
                    source_target: BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        // Block 1: observes `slot` in memory via scalar Load64, forcing Block 0 to flush it.
        let b1 = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![
                mk(
                    5,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    frame_key,
                    frame_row,
                    &[p_slot_b1],
                ),
                mk(
                    6,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    load64_row,
                    &[p_slot_b1, loaded_b1],
                ),
                mk(
                    9,
                    SelectedInstructionKind::CallUnit {
                        target: selected_instructions::SelectedCallTarget::Machine(
                            MachineId::new(2).unwrap(),
                        ),
                    },
                    call_key,
                    call_row,
                    &[loaded_b1],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: mk(
                    7,
                    SelectedInstructionKind::ReturnUnit,
                    ret_key,
                    ret_row,
                    &[],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };
        let b2 = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: mk(
                    8,
                    SelectedInstructionKind::ReturnUnit,
                    ret_key,
                    ret_row,
                    &[],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };
        func.blocks = SelectedBlocks::from(vec![b0, b1, b2]);

        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let out_insts = &func.blocks[0].instructions;
        let term = selected_instructions::terminator_instruction(&func.blocks[0].terminator);
        let cmp_idx = out_insts
            .iter()
            .position(|i| matches!(i.kind, SelectedInstructionKind::CompareI64Immediate { .. }))
            .unwrap_or_else(|| {
                panic!("target {target:?}: expected CompareI64Immediate: {out_insts:?}")
            });
        let flush_idx = out_insts
            .iter()
            .position(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::PackedStore128 { .. }
                        | SelectedInstructionKind::PackedStore128Frame { .. }
                )
            })
            .unwrap_or_else(|| {
                panic!("target {target:?}: expected flushed PackedStore128: {out_insts:?}")
            });
        assert!(
            flush_idx < cmp_idx,
            "target {target:?}: flushed PackedStore128 (idx {flush_idx}) must precede CompareI64Immediate (idx {cmp_idx}): {out_insts:?}"
        );
        for trailing in &out_insts[(cmp_idx + 1)..] {
            assert!(
                !trailing
                    .clobbers
                    .iter()
                    .any(|u| term.implicit_uses.contains(u)),
                "target {target:?}: instruction after CompareI64Immediate must not clobber terminator flags: {trailing:?}"
            );
        }
    }
}

#[test]
fn coalesces_32byte_vec256_external_copies_into_packed_load_store_256() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::macos_x64())
        .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let load256_key = keys.packed_load_256.expect("x86-64 packed_load_256");
    let store256_key = keys.packed_store_256.expect("x86-64 packed_store_256");
    let add_key = keys
        .packed_add_f32x8_reg
        .expect("x86-64 packed_add_f32x8_reg");
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();

    let src_a = VirtualRegisterId(0);
    let src_b = VirtualRegisterId(1);
    let dst_ext = VirtualRegisterId(2);
    let lp_a = VirtualRegisterId(3);
    let lp_b = VirtualRegisterId(4);
    let lp_out = VirtualRegisterId(5);
    let tmp_a = [
        VirtualRegisterId(6),
        VirtualRegisterId(7),
        VirtualRegisterId(8),
        VirtualRegisterId(9),
    ];
    let tmp_b = [
        VirtualRegisterId(10),
        VirtualRegisterId(11),
        VirtualRegisterId(12),
        VirtualRegisterId(13),
    ];
    let tmp_out = [
        VirtualRegisterId(14),
        VirtualRegisterId(15),
        VirtualRegisterId(16),
        VirtualRegisterId(17),
    ];
    let va = VirtualRegisterId(18);
    let vb = VirtualRegisterId(19);
    let vout = VirtualRegisterId(20);

    let slot_a = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };
    let slot_b = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(2).unwrap(),
        place: semantic_vocabulary::PlaceId::new(2).unwrap(),
    };
    let slot_out = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(3).unwrap(),
        place: semantic_vocabulary::PlaceId::new(3).unwrap(),
    };

    let gpr = fa_row.operands[0].class;
    let vec256 = load256_row.operands[1].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let mut vregs: Vec<VirtualRegister> = [src_a, src_b, dst_ext]
        .into_iter()
        .enumerate()
        .map(|(i, id)| VirtualRegister {
            id,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(i as u64 + 1).unwrap(),
                parameter_index: i,
            },
            definition_site: None,
            entry_fixed_view: None,
        })
        .collect();
    for id in 3u32..18u32 {
        vregs.push(VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(id),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }
    for id in 18u32..21u32 {
        vregs.push(VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u128_ty,
            class: vec256,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(id),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }

    let mk =
        |id, kind, constraint, row: &RegisterInstructionConstraint, ops: &[VirtualRegisterId]| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint,
                operands: ops
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| op_from(row, i, v))
                    .collect(),
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            }
        };

    let mut insts = Vec::new();
    let mut next_id = 0u32;
    let push_copy_32 = |insts: &mut Vec<SelectedInstruction>,
                        next_id: &mut u32,
                        src: VirtualRegisterId,
                        dst_slot: Option<(LocalStorageSlotId, VirtualRegisterId)>,
                        dst_ptr: VirtualRegisterId,
                        tmps: [VirtualRegisterId; 4]| {
        if let Some((slot, lp)) = dst_slot {
            insts.push(mk(
                *next_id,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[lp],
            ));
            *next_id += 1;
        }
        for (lane, &tmp) in tmps.iter().enumerate() {
            insts.push(mk(
                *next_id,
                SelectedInstructionKind::Load64 {
                    byte_offset: (lane as u32) * 8,
                },
                load64_key,
                load64_row,
                &[src, tmp],
            ));
            *next_id += 1;
        }
        for (lane, &tmp) in tmps.iter().enumerate() {
            insts.push(mk(
                *next_id,
                SelectedInstructionKind::Store {
                    byte_offset: (lane as u32) * 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[dst_ptr, tmp],
            ));
            *next_id += 1;
        }
    };

    push_copy_32(
        &mut insts,
        &mut next_id,
        src_a,
        Some((slot_a, lp_a)),
        lp_a,
        tmp_a,
    );
    push_copy_32(
        &mut insts,
        &mut next_id,
        src_b,
        Some((slot_b, lp_b)),
        lp_b,
        tmp_b,
    );
    insts.push(mk(
        next_id,
        SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
        load256_key,
        load256_row,
        &[lp_a, va],
    ));
    next_id += 1;
    insts.push(mk(
        next_id,
        SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
        load256_key,
        load256_row,
        &[lp_b, vb],
    ));
    next_id += 1;
    insts.push(mk(
        next_id,
        SelectedInstructionKind::PackedAddF32x8Reg,
        add_key,
        add_row,
        &[va, vb, vout],
    ));
    next_id += 1;
    insts.push(mk(
        next_id,
        SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot_out),
            byte_offset: 0,
        },
        fa_key,
        fa_row,
        &[lp_out],
    ));
    next_id += 1;
    insts.push(mk(
        next_id,
        SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
        store256_key,
        store256_row,
        &[lp_out, vout],
    ));
    next_id += 1;
    push_copy_32(&mut insts, &mut next_id, lp_out, None, dst_ext, tmp_out);

    let mut func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: slot_a,
                byte_size: 32,
                alignment: 32,
            },
            SelectedLocalStorageSlot {
                id: slot_b,
                byte_size: 32,
                alignment: 32,
            },
            SelectedLocalStorageSlot {
                id: slot_out,
                byte_size: 32,
                alignment: 32,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(next_id),
        ret_key,
    );

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    let load256_count = kinds
        .iter()
        .filter(|k| matches!(k, SelectedInstructionKind::PackedLoad256 { byte_offset: 0 }))
        .count();
    let store256_count = kinds
        .iter()
        .filter(|k| {
            matches!(
                k,
                SelectedInstructionKind::PackedStore256 { byte_offset: 0 }
            )
        })
        .count();
    assert_eq!(
        load256_count, 2,
        "expected both 32-byte input copies to coalesce into PackedLoad256: kinds={kinds:?}"
    );
    assert_eq!(
        store256_count, 1,
        "expected 32-byte output copy to coalesce into PackedStore256: kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedAddF32x8Reg),
        "expected PackedAddF32x8Reg to remain: kinds={kinds:?}"
    );
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::Load64 { .. } | SelectedInstructionKind::Store { .. }
        )),
        "expected all 64-bit copy loads/stores to be eliminated: kinds={kinds:?}"
    );
}

#[test]
fn cleanup_invalidates_cached_load_on_copy_bytes_destination_not_source() {
    use semantic_vocabulary::{OperationId, PlaceId};

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let load64_frame_key = keys.load64_frame.unwrap();
        let store_key = keys.store.unwrap();
        let mat_key = keys.materialize_i64;
        let copy_bytes_key = keys.copy_bytes.unwrap();
        let ret_key = keys.return_unit;

        let fa_row = env.constraint(fa_key).unwrap();
        let load64_frame_row = env.constraint(load64_frame_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let mat_row = env.constraint(mat_key).unwrap();
        let copy_bytes_row = env.constraint(copy_bytes_key).unwrap();
        let gpr64 = fa_row.operands[0].class;

        let op1 = OperationId::new(1).unwrap();
        let src_slot = LocalStorageSlotId::Structural {
            operation: op1,
            place: PlaceId::new(10).unwrap(),
        };
        let dst_slot = LocalStorageSlotId::Structural {
            operation: op1,
            place: PlaceId::new(11).unwrap(),
        };

        let out_ptr = VirtualRegisterId(0);
        let p_src = VirtualRegisterId(1);
        let p_dst = VirtualRegisterId(2);
        let v_before = VirtualRegisterId(3);
        let copy_len = VirtualRegisterId(4);
        let v_after = VirtualRegisterId(5);

        let entry_vreg = |id, parameter_index, sv| VirtualRegister {
            id,
            scalar_type: i64_ty(),
            class: gpr64,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index,
                source_value: ValueId::new(sv).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let scratch_vreg = |id, inst_id, operand| VirtualRegister {
            id,
            scalar_type: i64_ty(),
            class: gpr64,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(inst_id),
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk = |id: u32,
                  kind: SelectedInstructionKind,
                  constraint: register_model::RegisterConstraintKey,
                  row: &RegisterInstructionConstraint,
                  ops: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: make_operands(row, ops),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let mut vregs = vec![
            entry_vreg(out_ptr, 0, 1),
            scratch_vreg(p_src, 1, 0),
            scratch_vreg(p_dst, 2, 0),
            scratch_vreg(v_before, 3, 0),
            scratch_vreg(copy_len, 4, 0),
            scratch_vreg(v_after, 6, 0),
        ];
        let mut next_vreg = 6u32;
        let mut pad_ops = |inst_id: u32,
                           row: &RegisterInstructionConstraint,
                           base: &[VirtualRegisterId]|
         -> Vec<VirtualRegisterId> {
            let mut ops = base.to_vec();
            while ops.len() < row.operands.len() {
                let id = VirtualRegisterId(next_vreg);
                next_vreg += 1;
                vregs.push(scratch_vreg(id, inst_id, ops.len() as u16));
                ops.push(id);
            }
            ops
        };

        // Load from dst_slot -> CopyBytes(p_src -> p_dst, 8) -> reload dst_slot.
        // Because CopyBytes writes operands[1] (p_dst), the second load from dst_slot
        // must NOT be forwarded from v_before.
        let ops3 = pad_ops(3, load64_frame_row, &[v_before]);
        let ops5 = pad_ops(5, copy_bytes_row, &[p_src, p_dst, copy_len]);
        let ops6 = pad_ops(6, load64_frame_row, &[v_after]);
        let insts = vec![
            mk(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(src_slot),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[p_src],
            ),
            mk(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(dst_slot),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[p_dst],
            ),
            mk(
                3,
                SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(dst_slot),
                    byte_offset: 0,
                },
                load64_frame_key,
                load64_frame_row,
                &ops3,
            ),
            mk(
                4,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(8),
                },
                mat_key,
                mat_row,
                &[copy_len],
            ),
            mk(
                5,
                SelectedInstructionKind::CopyBytes,
                copy_bytes_key,
                copy_bytes_row,
                &ops5,
            ),
            mk(
                6,
                SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(dst_slot),
                    byte_offset: 0,
                },
                load64_frame_key,
                load64_frame_row,
                &ops6,
            ),
            mk(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[out_ptr, v_before],
            ),
            mk(
                8,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[out_ptr, v_after],
            ),
        ];

        let mut func = base_function(
            vec![
                SelectedLocalStorageSlot {
                    id: src_slot,
                    byte_size: 16,
                    alignment: 8,
                },
                SelectedLocalStorageSlot {
                    id: dst_slot,
                    byte_size: 16,
                    alignment: 8,
                },
            ],
            vregs,
            insts,
            SelectedInstructionId(9),
            ret_key,
        );

        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let out_insts = &func.blocks[0].instructions;
        let dst_loads: Vec<_> = out_insts
            .iter()
            .filter(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::Load64Frame {
                        slot: FrameStorageSlotId::Local(s),
                        ..
                    } if s == dst_slot
                ) || matches!(i.kind, SelectedInstructionKind::Load64 { .. })
            })
            .collect();
        assert_eq!(
            dst_loads.len(),
            2,
            "target {target:?}: CopyBytes targeting dst_slot (operands[1]) must invalidate cached load of dst_slot: {out_insts:?}"
        );
    }
}

#[test]
fn cleanup_invalidates_cached_ptr_load_on_store32_frame_to_escaped_slot() {
    use semantic_vocabulary::{OperationId, PlaceId};

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let load64_key = keys.load64.unwrap();
        let store_key = keys.store.unwrap();
        let store32_frame_key = keys.store32_frame.unwrap();
        let ret_key = keys.return_unit;

        let fa_row = env.constraint(fa_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let store32_frame_row = env.constraint(store32_frame_key).unwrap();
        let gpr64 = fa_row.operands[0].class;

        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(12).unwrap(),
        };

        let out_ptr = VirtualRegisterId(0);
        let val32 = VirtualRegisterId(1);
        let p_slot = VirtualRegisterId(2);
        let v_before = VirtualRegisterId(3);
        let v_after = VirtualRegisterId(4);

        let entry_vreg = |id, parameter_index, sv| VirtualRegister {
            id,
            scalar_type: i64_ty(),
            class: gpr64,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index,
                source_value: ValueId::new(sv).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let scratch_vreg = |id, inst_id, operand| VirtualRegister {
            id,
            scalar_type: i64_ty(),
            class: gpr64,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(inst_id),
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk = |id: u32,
                  kind: SelectedInstructionKind,
                  constraint: register_model::RegisterConstraintKey,
                  row: &RegisterInstructionConstraint,
                  ops: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: make_operands(row, ops),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let mut vregs = vec![
            entry_vreg(out_ptr, 0, 1),
            entry_vreg(val32, 1, 2),
            scratch_vreg(p_slot, 1, 0),
            scratch_vreg(v_before, 3, 1),
            scratch_vreg(v_after, 5, 1),
        ];
        let mut ops4 = vec![val32];
        if store32_frame_row.operands.len() == 2 {
            let scratch = VirtualRegisterId(5);
            vregs.push(scratch_vreg(scratch, 4, 1));
            ops4.push(scratch);
        }

        // Escape `p_slot` by storing its address to `out_ptr`, then load through `p_slot`,
        // overwrite the low 32 bits via `Store32Frame`, and reload through `p_slot`.
        // The second load must NOT be forwarded from `v_before`.
        let insts = vec![
            mk(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[p_slot],
            ),
            mk(
                2,
                SelectedInstructionKind::Store {
                    byte_offset: 16,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[out_ptr, p_slot],
            ),
            mk(
                3,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[p_slot, v_before],
            ),
            mk(
                4,
                SelectedInstructionKind::Store32Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                store32_frame_key,
                store32_frame_row,
                &ops4,
            ),
            mk(
                5,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[p_slot, v_after],
            ),
            mk(
                6,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[out_ptr, v_before],
            ),
            mk(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[out_ptr, v_after],
            ),
        ];

        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 8,
            }],
            vregs,
            insts,
            SelectedInstructionId(8),
            ret_key,
        );

        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let out_insts = &func.blocks[0].instructions;
        let loads: Vec<_> = out_insts
            .iter()
            .filter(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::Load64 { .. }
                        | SelectedInstructionKind::Load64Frame { .. }
                )
            })
            .collect();
        assert_eq!(
            loads.len(),
            2,
            "target {target:?}: Store32Frame to escaped slot must invalidate cached pointer loads: {out_insts:?}"
        );
    }
}

#[test]
fn promotes_dynamic_fpr_f32x4_f64x2_splats_and_8byte_u8x8_splat_without_stack_stores() {
    use semantic_vocabulary::{OperationId, PlaceId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let store_key = keys.store.unwrap();
    let f32_to_bits_key = keys.float32_to_bits.unwrap();
    let store_f64_frame_key = keys.store_float64_frame.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let widen_u8x8_key = keys.packed_widen_u8x8_to_i16x8.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let f32_to_bits_row = env.constraint(f32_to_bits_key).unwrap();
    let store_f64_frame_row = env.constraint(store_f64_frame_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let widen_u8x8_row = env.constraint(widen_u8x8_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();

    let gpr_class = fa_row.operands[0].class;
    let fpr_class = store_f64_frame_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let f32_ty = ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32);
    let f64_ty = ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64);

    let slot_f32 = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let slot_f64 = LocalStorageSlotId::Structural {
        operation: OperationId::new(2).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };
    let slot_u8 = LocalStorageSlotId::Structural {
        operation: OperationId::new(3).unwrap(),
        place: PlaceId::new(3).unwrap(),
    };

    let v_f32 = VirtualRegisterId(0);
    let v_f64 = VirtualRegisterId(1);
    let v_u8 = VirtualRegisterId(2);
    let out_ptr = VirtualRegisterId(3);
    let p_f32 = VirtualRegisterId(4);
    let p_f64 = VirtualRegisterId(5);
    let p_u8 = VirtualRegisterId(6);
    let bits_f32 = VirtualRegisterId(7);
    let vec_f32 = VirtualRegisterId(8);
    let vec_f64 = VirtualRegisterId(9);

    let param = |id: VirtualRegisterId,
                 class: register_model::RegisterClassId,
                 scalar_type: ScalarType,
                 idx: u64| VirtualRegister {
        id,
        class,
        scalar_type,
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(idx + 1).unwrap(),
            parameter_index: idx as usize,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let scratch = |id: VirtualRegisterId,
                   class: register_model::RegisterClassId,
                   scalar_type: ScalarType,
                   inst: u32,
                   operand: u16| VirtualRegister {
        id,
        class,
        scalar_type,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(inst),
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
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

    let vregs = vec![
        param(v_f32, fpr_class, f32_ty, 0),
        param(v_f64, fpr_class, f64_ty, 1),
        param(v_u8, gpr_class, i64_ty(), 2),
        param(out_ptr, gpr_class, i64_ty(), 3),
        scratch(p_f32, gpr_class, i64_ty(), 0, 0),
        scratch(p_f64, gpr_class, i64_ty(), 1, 0),
        scratch(p_u8, gpr_class, i64_ty(), 2, 0),
        scratch(bits_f32, gpr_class, i64_ty(), 3, 1),
        scratch(vec_f32, vec_class, u128_ty, 18, 1),
        scratch(vec_f64, vec_class, u128_ty, 19, 1),
    ];

    let mut insts = vec![
        mk(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_f32),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[p_f32],
        ),
        mk(
            1,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_f64),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[p_f64],
        ),
        mk(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_u8),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[p_u8],
        ),
        mk(
            3,
            SelectedInstructionKind::Float32ToBits,
            f32_to_bits_key,
            f32_to_bits_row,
            &[v_f32, bits_f32],
        ),
    ];
    let mut id = 4u32;
    for off in [0u32, 4, 8, 12] {
        insts.push(mk(
            id,
            SelectedInstructionKind::Store {
                byte_offset: off,
                byte_size: 4,
            },
            store_key,
            store_row,
            &[p_f32, bits_f32],
        ));
        id += 1;
    }
    for off in [0u32, 8] {
        insts.push(mk(
            id,
            SelectedInstructionKind::StoreFloat64Frame {
                slot: FrameStorageSlotId::Local(slot_f64),
                byte_offset: off,
            },
            store_f64_frame_key,
            store_f64_frame_row,
            &[v_f64],
        ));
        id += 1;
    }
    for off in 0..8u32 {
        insts.push(mk(
            id,
            SelectedInstructionKind::Store {
                byte_offset: off,
                byte_size: 1,
            },
            store_key,
            store_row,
            &[p_u8, v_u8],
        ));
        id += 1;
    }
    insts.extend([
        mk(
            id,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load128_key,
            load128_row,
            &[p_f32, vec_f32],
        ),
        mk(
            id + 1,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load128_key,
            load128_row,
            &[p_f64, vec_f64],
        ),
        mk(
            id + 2,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            store128_key,
            store128_row,
            &[out_ptr, vec_f32],
        ),
        mk(
            id + 3,
            SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
            store128_key,
            store128_row,
            &[out_ptr, vec_f64],
        ),
        mk(
            id + 4,
            SelectedInstructionKind::PackedWidenU8x8ToI16x8,
            widen_u8x8_key,
            widen_u8x8_row,
            &[p_u8, out_ptr],
        ),
    ]);

    let mut func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: slot_f32,
                byte_size: 16,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_f64,
                byte_size: 16,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_u8,
                byte_size: 8,
                alignment: 8,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(id + 5),
        ret_key,
    );

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let out = &func.blocks[0].instructions;
    assert!(
        out.iter().any(|i| matches!(
            i.kind,
            SelectedInstructionKind::PackedShuffleU32x4Reg { control: 0x00 }
        )),
        "expected dynamic f32x4 splat to promote to PackedShuffleU32x4Reg(0x00): {out:?}"
    );
    assert!(
        out.iter().any(|i| matches!(
            i.kind,
            SelectedInstructionKind::PackedShuffleU32x4Reg { control: 0x44 }
        )),
        "expected dynamic f64x2 splat to promote to PackedShuffleU32x4Reg(0x44): {out:?}"
    );
    assert!(
        out.iter().any(|i| matches!(
            i.kind,
            SelectedInstructionKind::PackedBroadcastGpr {
                lane_bytes: 1,
                half_width: true
            }
        )),
        "expected dynamic u8x8 splat to promote to PackedBroadcastGpr(1, half_width=true): {out:?}"
    );
    assert!(
        !out.iter().any(|i| matches!(
            i.kind,
            SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::StoreFloat64Frame { .. }
        )),
        "expected zero scalar stack stores after splat promotion: {out:?}"
    );
}

#[test]
fn promotes_shifted_gpr_splat_to_broadcast_without_local_stores() {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let frame_key = keys.frame_address.unwrap();
        let store_key = keys.store.unwrap();
        let ext_key = keys.extend_integer_word;
        let add_key = keys.packed_add_i16x8.unwrap();
        let ret_key = keys.return_unit;
        let frame_row = env.constraint(frame_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let ext_row = env.constraint(ext_key).unwrap();
        let add_row = env.constraint(add_key).unwrap();
        let gpr_class = frame_row.operands[0].class;

        let mk = |id: u32,
                  kind: SelectedInstructionKind,
                  constraint: register_model::RegisterConstraintKey,
                  row: &RegisterInstructionConstraint,
                  vregs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: make_operands(row, vregs),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        // Pattern: `(dif >> 48) as u16` splatted into a 16-byte local slot via 8x 2-byte stores
        // and consumed by a packed vector op must promote directly to `PackedBroadcastGpr(2)`
        // with zero local stack stores.
        let dif_in = VirtualRegisterId(0);
        let other_ptr = VirtualRegisterId(1);
        let out_ptr = VirtualRegisterId(2);
        let shifted = VirtualRegisterId(3);
        let slot_ptr = VirtualRegisterId(4);
        let slot = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        };

        let mut vregs: Vec<VirtualRegister> = [dif_in, other_ptr, out_ptr]
            .into_iter()
            .enumerate()
            .map(|(i, id)| VirtualRegister {
                id,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(i as u64 + 1).unwrap(),
                    parameter_index: i,
                },
                definition_site: None,
                entry_fixed_view: None,
            })
            .collect();
        vregs.push(VirtualRegister {
            id: shifted,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        vregs.push(VirtualRegister {
            id: slot_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });

        let mut insts = vec![
            mk(
                0,
                SelectedInstructionKind::ShiftRightU64Immediate { shift: 48 },
                ext_key,
                ext_row,
                &[dif_in, shifted],
            ),
            mk(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[slot_ptr],
            ),
        ];
        let mut next_id = 2u32;
        for lane in 0..8u32 {
            insts.push(mk(
                next_id,
                SelectedInstructionKind::Store {
                    byte_offset: lane * 2,
                    byte_size: 2,
                },
                store_key,
                store_row,
                &[slot_ptr, shifted],
            ));
            next_id += 1;
        }
        insts.push(mk(
            next_id,
            SelectedInstructionKind::PackedAddI16x8,
            add_key,
            add_row,
            &[slot_ptr, other_ptr, out_ptr],
        ));
        next_id += 1;

        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 16,
            }],
            vregs,
            insts,
            SelectedInstructionId(next_id),
            ret_key,
        );
        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            kinds.contains(&SelectedInstructionKind::PackedBroadcastGpr {
                lane_bytes: 2,
                half_width: false,
            }),
            "{target:?}: expected shifted u16 splat to promote to PackedBroadcastGpr(2): kinds={kinds:?}"
        );
        assert!(
            !kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::Store { .. })),
            "{target:?}: expected all local Store instructions eliminated: kinds={kinds:?}"
        );
    }
}

#[test]
fn forwards_packed_reduce_int_reg_local_store_load32_without_stack_roundtrip() {
    use selected_instructions::PackedIntReduceOp as R;
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let frame_key = keys.frame_address.unwrap();
        let load128_key = keys.packed_load_128.unwrap();
        let reduce_key = keys.packed_reduce_int_reg.unwrap();
        let store_key = keys.store.unwrap();
        let load32_key = keys.load32.unwrap();
        let ret_key = keys.return_unit;
        let frame_row = env.constraint(frame_key).unwrap();
        let load128_row = env.constraint(load128_key).unwrap();
        let reduce_row = env.constraint(reduce_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let load32_row = env.constraint(load32_key).unwrap();
        let gpr_class = frame_row.operands[0].class;
        let vec_class = load128_row.operands[1].class;

        let mk = |id: u32,
                  kind: SelectedInstructionKind,
                  constraint: register_model::RegisterConstraintKey,
                  row: &RegisterInstructionConstraint,
                  vregs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: make_operands(row, vregs),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        for op in [R::AddI16x8, R::MinU16x8, R::MaxU16x8, R::AddU8x16] {
            let in_ptr = VirtualRegisterId(0);
            let out_ptr = VirtualRegisterId(1);
            let vec_reg = VirtualRegisterId(2);
            let red_gpr = VirtualRegisterId(3);
            let slot_ptr = VirtualRegisterId(4);
            let loaded_gpr = VirtualRegisterId(5);
            let slot = LocalStorageSlotId::Structural {
                operation: semantic_vocabulary::OperationId::new(1).unwrap(),
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            };

            let vregs = vec![
                VirtualRegister {
                    id: in_ptr,
                    scalar_type: i64_ty(),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: out_ptr,
                    scalar_type: i64_ty(),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(2).unwrap(),
                        parameter_index: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: vec_reg,
                    scalar_type: packed_vector_scalar_type(),
                    class: vec_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: red_gpr,
                    scalar_type: i64_ty(),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: slot_ptr,
                    scalar_type: i64_ty(),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: loaded_gpr,
                    scalar_type: i64_ty(),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(4),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];

            let insts = vec![
                mk(
                    0,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    load128_row,
                    &[in_ptr, vec_reg],
                ),
                mk(
                    1,
                    SelectedInstructionKind::PackedReduceIntReg { op },
                    reduce_key,
                    reduce_row,
                    &[vec_reg, red_gpr],
                ),
                mk(
                    2,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    frame_key,
                    frame_row,
                    &[slot_ptr],
                ),
                mk(
                    3,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 4,
                    },
                    store_key,
                    store_row,
                    &[slot_ptr, red_gpr],
                ),
                mk(
                    4,
                    SelectedInstructionKind::Load32 { byte_offset: 0 },
                    load32_key,
                    load32_row,
                    &[slot_ptr, loaded_gpr],
                ),
                mk(
                    5,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 4,
                    },
                    store_key,
                    store_row,
                    &[out_ptr, loaded_gpr],
                ),
            ];

            let mut func = base_function(
                vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 4,
                    alignment: 4,
                }],
                vregs,
                insts,
                SelectedInstructionId(6),
                ret_key,
            );
            promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

            let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
            assert!(
                kinds.contains(&SelectedInstructionKind::PackedReduceIntReg { op }),
                "{target:?} {op:?}: expected PackedReduceIntReg to be preserved: kinds={kinds:?}"
            );
            assert!(
                !kinds
                    .iter()
                    .any(|k| matches!(k, SelectedInstructionKind::Load32 { .. })),
                "{target:?} {op:?}: expected local Load32 roundtrip to be forwarded away: kinds={kinds:?}"
            );
            assert!(
                !kinds
                    .iter()
                    .any(|k| matches!(k, SelectedInstructionKind::FrameAddress { .. })),
                "{target:?} {op:?}: expected dead local slot FrameAddress to be eliminated: kinds={kinds:?}"
            );
        }
    }
}

fn promote_split_vector_blocks(narrow_chunks: u32) -> SelectedFunction {
    use selected_instructions::SelectedSuccessor;
    use semantic_vocabulary::{OperationId, PlaceId};
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let load256_key = keys.packed_load_256.expect("x86-64 packed_load_256");
    let store256_key = keys.packed_store_256.expect("x86-64 packed_store_256");
    let fa_key = keys.frame_address.unwrap();
    let cmp0_key = keys.compare_i64_zero;
    let br_key = keys.conditional_branch;
    let jmp_key = keys.jump;
    let ret_key = keys.return_unit;

    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    let cmp0_row = env.constraint(cmp0_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let jmp_row = env.constraint(jmp_key).unwrap();

    let gpr_class = fa_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u256_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).unwrap());

    let acc_slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };

    let in_ptr = VirtualRegisterId(0);
    let out_ptr = VirtualRegisterId(1);
    let cond = VirtualRegisterId(2);
    let p_entry = VirtualRegisterId(3);
    let v_init = VirtualRegisterId(4);
    let p_b3 = VirtualRegisterId(5);
    let v_b3 = VirtualRegisterId(6);
    let p_b5 = VirtualRegisterId(7);
    let v_b5 = VirtualRegisterId(8);

    let vregs = vec![
        VirtualRegister {
            id: in_ptr,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: out_ptr,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 1,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: cond,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 2,
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: p_entry,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_init,
            scalar_type: u256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: p_b3,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(30),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_b3,
            scalar_type: u256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(31),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: p_b5,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(50),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_b5,
            scalar_type: u256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(51),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              key: register_model::RegisterConstraintKey,
              row: &register_model::RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &vr)| SelectedOperand {
                operand: i as u16,
                virtual_register: vr,
                access: row.operands[i].access,
                class: row.operands[i].class,
                fixed_view: row.operands[i].fixed_view,
                tied_to: row.operands[i].tied_to,
                early_clobber: row.operands[i].early_clobber,
            })
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_succ = |edge: u64, blk: u32, src: u64| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        block: SelectedBlockId(blk),
        source_target: BlockId::new(src).unwrap(),
        bindings: vec![],
        structural_bindings: vec![],
        structural_case: None,
        work: vec![],
    };
    let mk_jump = |id: u32, edge: u64, blk: u32, src: u64| SelectedTerminator::Jump {
        instruction: mk(id, SelectedInstructionKind::Jump, jmp_key, jmp_row, &[]),
        successor: mk_succ(edge, blk, src),
    };
    let mk_br = |id: u32, e_z: u64, b_z: u32, s_z: u64, e_nz: u64, b_nz: u32, s_nz: u64| {
        SelectedTerminator::ConditionalBranchZero {
            instruction: mk(
                id,
                SelectedInstructionKind::ConditionalBranchZero,
                br_key,
                br_row,
                &[],
            ),
            when_zero: mk_succ(e_z, b_z, s_z),
            when_nonzero: mk_succ(e_nz, b_nz, s_nz),
        }
    };
    let mk_ret = |id: u32, edge: u64| SelectedTerminator::Return {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: ret_key,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        psi_return_edge: EdgeId::new(edge).unwrap(),
    };

    // CFG:
    //   B0 -> B1 (join) | B2 -> B1 (join)
    //   B1 (receives vec256 param p1) -> B3 (join, receives vec256 param p3) | B4 (inherits p1)
    //   B4 -> B3 (passes p1 -> p3) | B5 (inherits p1 and uses acc_slot)
    // Without forwarding p1 directly on B4->B3, B4 would copy p1 -> copy_vreg while p1 stays
    // live into B5, causing p1 and copy_vreg to interfere in the same SameHomeComponent.
    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: acc_slot,
            byte_size: 32,
            alignment: 32,
        }],
        vregs,
        vec![],
        SelectedInstructionId(99),
        ret_key,
    );
    func.blocks = SelectedBlocks::from(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(acc_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_entry],
                ),
                mk(
                    1,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    load256_key,
                    load256_row,
                    &[in_ptr, v_init],
                ),
                mk(
                    2,
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    store256_key,
                    store256_row,
                    &[p_entry, v_init],
                ),
                mk(
                    3,
                    SelectedInstructionKind::CompareI64Zero,
                    cmp0_key,
                    cmp0_row,
                    &[cond],
                ),
            ],
            terminator: mk_br(4, 1, 1, 2, 2, 2, 3),
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk(
                10,
                SelectedInstructionKind::CompareI64Zero,
                cmp0_key,
                cmp0_row,
                &[cond],
            )],
            terminator: mk_br(11, 3, 3, 4, 4, 4, 5),
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![],
            terminator: mk_jump(20, 5, 1, 2),
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![
                mk(
                    30,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(acc_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_b3],
                ),
                mk(
                    31,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    load256_key,
                    load256_row,
                    &[p_b3, v_b3],
                ),
                mk(
                    32,
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    store256_key,
                    store256_row,
                    &[out_ptr, v_b3],
                ),
            ],
            terminator: mk_ret(33, 6),
        },
        SelectedBlock {
            id: SelectedBlockId(4),
            origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
            instructions: vec![mk(
                40,
                SelectedInstructionKind::CompareI64Zero,
                cmp0_key,
                cmp0_row,
                &[cond],
            )],
            terminator: mk_br(41, 7, 3, 4, 8, 5, 6),
        },
        SelectedBlock {
            id: SelectedBlockId(5),
            origin: SelectedBlockOrigin::Source(BlockId::new(6).unwrap()),
            instructions: vec![
                mk(
                    50,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(acc_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_b5],
                ),
                mk(
                    51,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    load256_key,
                    load256_row,
                    &[p_b5, v_b5],
                ),
                mk(
                    52,
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    store256_key,
                    store256_row,
                    &[out_ptr, v_b5],
                ),
            ],
            terminator: mk_ret(53, 9),
        },
    ]);

    // Add disjoint 16-byte chunks after the original 32-byte accumulator.
    // Each chunk is initialized before the split and consumed after the join.
    let load = keys.packed_load_128.unwrap();
    let store = keys.packed_store_128.unwrap();
    let load_row = env.constraint(load).unwrap();
    let store_row = env.constraint(store).unwrap();
    let class = load_row.operands[1].class;
    if narrow_chunks != 0 {
        Arc::make_mut(&mut func.contracts).local_storage_slots[0].byte_size = 160;
    }
    for chunk in 0..narrow_chunks {
        let byte_offset = 32 + 16 * chunk;
        for (block, input, output, instruction) in [
            (0, in_ptr, p_entry, 60 + chunk * 4),
            (3, p_b3, out_ptr, 62 + chunk * 4),
        ] {
            let register = VirtualRegisterId(func.virtual_registers.len() as u32);
            func.virtual_registers.push(VirtualRegister {
                scalar_type: packed_vector_scalar_type(),
                ..make_vreg(register, class, SelectedInstructionId(instruction), 1)
            });
            func.blocks[block].instructions.splice(
                1..1,
                [
                    mk(
                        instruction,
                        SelectedInstructionKind::PackedLoad128 { byte_offset },
                        load,
                        load_row,
                        &[input, register],
                    ),
                    mk(
                        instruction + 1,
                        SelectedInstructionKind::PackedStore128 { byte_offset },
                        store,
                        store_row,
                        &[output, register],
                    ),
                ],
            );
        }
    }
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();
    func
}

#[test]
fn mixed_vector_widths_share_the_branch_parameter_budget() {
    for (narrow_chunks, expected_wide) in [(7, 1), (8, 0)] {
        let function = promote_split_vector_blocks(narrow_chunks);
        let incoming = terminator_successors(&function.blocks[0].terminator);
        let bindings = &incoming[0].bindings;
        assert_eq!(bindings.len(), 8);
        assert_eq!(
            bindings
                .iter()
                .filter(|binding| binding.semantic.scalar_type
                    == vec256_promotion::packed_vec256_scalar_type())
                .count(),
            expected_wide
        );
    }
}

#[test]
fn vec256_promotion_forwarded_param_across_split_block_avoids_same_home_interference() {
    let func = promote_split_vector_blocks(0);

    // B4 must forward B1's vec256 BlockParameter directly to B3 without emitting a
    // PackedCopy256Reg that would interfere with B1's param still live into B5.
    let b4_copies = func.blocks[4]
        .instructions
        .iter()
        .filter(|i| i.kind == SelectedInstructionKind::PackedCopy256Reg)
        .count();
    assert_eq!(
        b4_copies, 0,
        "B4 must forward inherited vec256 param directly without PackedCopy256Reg: {:?}",
        func.blocks[4].instructions
    );
}

#[test]
fn vec256_forwards_only_private_slots_across_direct_calls() {
    use semantic_vocabulary::{OperationId, PlaceId};
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let load256_key = keys.packed_load_256.expect("x86-64 packed_load_256");
    let store256_key = keys.packed_store_256.expect("x86-64 packed_store_256");
    let fa_key = keys.frame_address.unwrap();
    let call_key = keys.call_unit[0];
    let ret_key = keys.return_unit;

    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    let call_row = env.constraint(call_key).unwrap();

    let gpr_class = fa_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u256_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).unwrap());

    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let in_ptr = VirtualRegisterId(0);
    let out_ptr = VirtualRegisterId(1);
    let slot_ptr = VirtualRegisterId(2);
    let v_in = VirtualRegisterId(3);
    let v_after = VirtualRegisterId(4);

    let vregs = vec![
        VirtualRegister {
            id: in_ptr,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: out_ptr,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 1,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: slot_ptr,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_in,
            scalar_type: u256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_after,
            scalar_type: u256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(4),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              key: register_model::RegisterConstraintKey,
              row: &register_model::RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &vr)| SelectedOperand {
                operand: i as u16,
                virtual_register: vr,
                access: row.operands[i].access,
                class: row.operands[i].class,
                fixed_view: row.operands[i].fixed_view,
                tied_to: row.operands[i].tied_to,
                early_clobber: row.operands[i].early_clobber,
            })
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[slot_ptr],
        ),
        mk(
            1,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[in_ptr, v_in],
        ),
        mk(
            2,
            SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            store256_key,
            store256_row,
            &[slot_ptr, v_in],
        ),
        mk(
            3,
            SelectedInstructionKind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Callable {
                    contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
                },
            },
            call_key,
            call_row,
            &[],
        ),
        mk(
            4,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[slot_ptr, v_after],
        ),
        mk(
            5,
            SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            store256_key,
            store256_row,
            &[out_ptr, v_after],
        ),
    ];

    let func = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 32,
            alignment: 32,
        }],
        vregs,
        insts,
        SelectedInstructionId(6),
        ret_key,
    );

    let mut direct = func.clone();
    direct.blocks[0].instructions[3].kind = SelectedInstructionKind::CallUnit {
        target: selected_instructions::SelectedCallTarget::Machine(MachineId::new(2).unwrap()),
    };
    let mut escaped = direct.clone();
    let argument_key = keys.call_unit[1];
    escaped.blocks[0].instructions[3] = mk(
        3,
        direct.blocks[0].instructions[3].kind,
        argument_key,
        env.constraint(argument_key).unwrap(),
        &[slot_ptr],
    );
    promote_and_simplify(std::slice::from_mut(&mut direct), &env).unwrap();
    assert!(
        !direct.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(
                instruction.kind,
                SelectedInstructionKind::FrameAddress { .. }
            ))
    );
    for mut func in [func, escaped] {
        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let call_pos = func.blocks[0]
            .instructions
            .iter()
            .position(|i| matches!(i.kind, SelectedInstructionKind::CallUnit { .. }))
            .expect("CallUnit must remain");
        let has_reload_after_call = func.blocks[0].instructions[call_pos + 1..]
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::PackedLoad256 { .. }));
        assert!(
            has_reload_after_call,
            "vec256_promotion must not forward v_in across CallUnit; expected PackedLoad256 reload after call: {:?}",
            func.blocks[0].instructions
        );
    }
}

#[test]
fn promotes_256bit_gpr_splat_for_1_2_4_8_byte_lanes_to_packed_broadcast_gpr256() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let frame_key = keys.frame_address.unwrap();
    let load256_key = keys.packed_load_256.unwrap();
    let store256_key = keys.packed_store_256.unwrap();
    let store_key = keys.store.unwrap();
    let store8_key = keys.store8_frame.unwrap();
    let store16_key = keys.store16_frame.unwrap();
    let store32_key = keys.store32_frame.unwrap();
    let store64_key = keys.store64.unwrap();
    let ret_key = keys.return_unit;

    let frame_row = env.constraint(frame_key).unwrap();
    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let store8_row = env.constraint(store8_key).unwrap();
    let store16_row = env.constraint(store16_key).unwrap();
    let store32_row = env.constraint(store32_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let gpr_class = frame_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              vregs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    for (lane_bytes, use_indirect_store) in [
        (1u8, false),
        (2u8, false),
        (2u8, true),
        (4u8, false),
        (8u8, false),
    ] {
        let scalar_val = VirtualRegisterId(0);
        let out_ptr = VirtualRegisterId(1);
        let slot_ptr = VirtualRegisterId(2);
        let loaded_vec = VirtualRegisterId(3);
        let mut next_vreg = 4u32;
        let mut extra_vregs = Vec::new();
        let slot = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        };

        let mut insts = vec![mk(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            frame_key,
            frame_row,
            &[slot_ptr],
        )];
        let mut next_id = 1u32;
        let lane_count = 32 / u32::from(lane_bytes);
        for lane in 0..lane_count {
            let off = lane * u32::from(lane_bytes);
            if use_indirect_store {
                insts.push(mk(
                    next_id,
                    SelectedInstructionKind::Store {
                        byte_offset: off,
                        byte_size: lane_bytes,
                    },
                    store_key,
                    store_row,
                    &[slot_ptr, scalar_val],
                ));
            } else {
                let (kind, key, row) = match lane_bytes {
                    1 => (
                        SelectedInstructionKind::Store8Frame {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: off,
                        },
                        store8_key,
                        store8_row,
                    ),
                    2 => (
                        SelectedInstructionKind::Store16Frame {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: off,
                        },
                        store16_key,
                        store16_row,
                    ),
                    4 => (
                        SelectedInstructionKind::Store32Frame {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: off,
                        },
                        store32_key,
                        store32_row,
                    ),
                    _ => (
                        SelectedInstructionKind::Store64 {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: off,
                        },
                        store64_key,
                        store64_row,
                    ),
                };
                let mut ops = vec![scalar_val];
                if row.operands.len() == 2 {
                    let scratch = VirtualRegisterId(next_vreg);
                    next_vreg += 1;
                    extra_vregs.push(VirtualRegister {
                        id: scratch,
                        scalar_type: i64_ty(),
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(next_id),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    ops.push(scratch);
                }
                insts.push(mk(next_id, kind, key, row, &ops));
            }
            next_id += 1;
        }
        let load_id = next_id;
        insts.push(mk(
            load_id,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[slot_ptr, loaded_vec],
        ));
        next_id += 1;
        insts.push(mk(
            next_id,
            SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            store256_key,
            store256_row,
            &[out_ptr, loaded_vec],
        ));
        next_id += 1;

        let vregs = vec![
            VirtualRegister {
                id: scalar_val,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: out_ptr,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: slot_ptr,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: loaded_vec,
                scalar_type: vec256_promotion::packed_vec256_scalar_type(),
                class: vec256_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(load_id),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let mut vregs = vregs;
        vregs.extend(extra_vregs);

        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 32,
                alignment: 32,
            }],
            vregs,
            insts,
            SelectedInstructionId(next_id),
            ret_key,
        );

        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            kinds.contains(&SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes }),
            "lane_bytes={lane_bytes} indirect={use_indirect_store}: expected PackedBroadcastGpr256, got {kinds:?}"
        );
        assert!(
            !kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::PackedLoad256 { .. }
                    | SelectedInstructionKind::Store { .. }
                    | SelectedInstructionKind::Store8Frame { .. }
                    | SelectedInstructionKind::Store16Frame { .. }
                    | SelectedInstructionKind::Store32Frame { .. }
                    | SelectedInstructionKind::Store64 { .. }
            )),
            "lane_bytes={lane_bytes} indirect={use_indirect_store}: expected scalar stores and PackedLoad256 to be eliminated, got {kinds:?}"
        );
    }
}

#[test]
fn promotes_256bit_zero_splat_to_packed_materialize_zero256() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let frame_key = keys.frame_address.unwrap();
    let load256_key = keys.packed_load_256.unwrap();
    let store256_key = keys.packed_store_256.unwrap();
    let store16_key = keys.store16_frame.unwrap();
    let mat_key = keys.materialize_i64;
    let ret_key = keys.return_unit;

    let frame_row = env.constraint(frame_key).unwrap();
    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let store16_row = env.constraint(store16_key).unwrap();
    let mat_row = env.constraint(mat_key).unwrap();
    let gpr_class = frame_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              vregs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let out_ptr = VirtualRegisterId(0);
    let zero_gpr = VirtualRegisterId(1);
    let slot_ptr = VirtualRegisterId(2);
    let loaded_vec = VirtualRegisterId(3);
    let mut next_vreg = 4u32;
    let mut extra_vregs = Vec::new();
    let slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };

    let mut insts = vec![
        mk(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            mat_key,
            mat_row,
            &[zero_gpr],
        ),
        mk(
            1,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            frame_key,
            frame_row,
            &[slot_ptr],
        ),
    ];
    let mut next_id = 2u32;
    for lane in 0..16u32 {
        let mut ops = vec![zero_gpr];
        if store16_row.operands.len() == 2 {
            let scratch = VirtualRegisterId(next_vreg);
            next_vreg += 1;
            extra_vregs.push(VirtualRegister {
                id: scratch,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(next_id),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            ops.push(scratch);
        }
        insts.push(mk(
            next_id,
            SelectedInstructionKind::Store16Frame {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: lane * 2,
            },
            store16_key,
            store16_row,
            &ops,
        ));
        next_id += 1;
    }
    let load_id = next_id;
    insts.push(mk(
        load_id,
        SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
        load256_key,
        load256_row,
        &[slot_ptr, loaded_vec],
    ));
    next_id += 1;
    insts.push(mk(
        next_id,
        SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
        store256_key,
        store256_row,
        &[out_ptr, loaded_vec],
    ));
    next_id += 1;

    let vregs = vec![
        VirtualRegister {
            id: out_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: zero_gpr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: slot_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: loaded_vec,
            scalar_type: vec256_promotion::packed_vec256_scalar_type(),
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(load_id),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut vregs = vregs;
    vregs.extend(extra_vregs);

    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 32,
            alignment: 32,
        }],
        vregs,
        insts,
        SelectedInstructionId(next_id),
        ret_key,
    );

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedMaterializeZero256),
        "expected PackedMaterializeZero256 for zero splat, got {kinds:?}"
    );
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::Store16Frame { .. }
                | SelectedInstructionKind::PackedBroadcastGpr256 { .. }
        )),
        "expected scalar stores and PackedLoad256 to be eliminated for zero splat, got {kinds:?}"
    );
}

#[test]
fn specializes_cross_block_local_descriptor_encoded_scalar_load_and_store() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let frame_key = keys.frame_address.unwrap();
    let mat_key = keys.materialize_i64;
    let store64_key = keys.store64.unwrap();
    let load64_key = keys.load64.unwrap();
    let load_enc_key = keys.load_encoded_scalar.unwrap();
    let store_enc_key = keys.store_encoded_scalar.unwrap();
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;

    let frame_row = env.constraint(frame_key).unwrap();
    let mat_row = env.constraint(mat_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let load_enc_row = env.constraint(load_enc_key).unwrap();
    let store_enc_row = env.constraint(store_enc_key).unwrap();
    let jump_row = env.constraint(jump_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();
    let gpr_class = frame_row.operands[0].class;

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              vregs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let target_ptr = VirtualRegisterId(0);
    let desc_ptr = VirtualRegisterId(1);
    let codec_const = VirtualRegisterId(2);
    let loaded_ptr = VirtualRegisterId(3);
    let loaded_codec = VirtualRegisterId(4);
    let c0 = VirtualRegisterId(5);
    let c1 = VirtualRegisterId(6);
    let c2 = VirtualRegisterId(7);
    let loaded_val = VirtualRegisterId(8);
    let c3 = VirtualRegisterId(9);
    let c4 = VirtualRegisterId(10);
    let c5 = VirtualRegisterId(11);
    let mut next_vreg = 12u32;
    let mut extra_vregs = Vec::new();

    let desc_slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };

    let mut store_ptr_ops = vec![target_ptr];
    if store64_row.operands.len() == 2 {
        let s = VirtualRegisterId(next_vreg);
        next_vreg += 1;
        extra_vregs.push(VirtualRegister {
            id: s,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(2),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        store_ptr_ops.push(s);
    }
    let mut store_codec_ops = vec![codec_const];
    if store64_row.operands.len() == 2 {
        let s = VirtualRegisterId(next_vreg);
        extra_vregs.push(VirtualRegister {
            id: s,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(3),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        store_codec_ops.push(s);
    }

    // Block 0: initialize local 16-byte scalar descriptor `(target_ptr, 0x104 [signed i32])` and jump to Block 1.
    let block0 = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![
            mk(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(desc_slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[desc_ptr],
            ),
            mk(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0x104),
                },
                mat_key,
                mat_row,
                &[codec_const],
            ),
            mk(
                2,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(desc_slot),
                    byte_offset: 0,
                },
                store64_key,
                store64_row,
                &store_ptr_ops,
            ),
            mk(
                3,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(desc_slot),
                    byte_offset: 8,
                },
                store64_key,
                store64_row,
                &store_codec_ops,
            ),
        ],
        terminator: SelectedTerminator::Jump {
            instruction: mk(4, SelectedInstructionKind::Jump, jump_key, jump_row, &[]),
            successor: selected_instructions::SelectedSuccessor {
                block: SelectedBlockId(1),
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                source_target: BlockId::new(2).unwrap(),
                psi_edge: Some(EdgeId::new(1).unwrap()),
                structural_case: None,
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                work: Vec::new(),
            },
        },
    };

    // Block 1: reload `(ptr, codec)` from `desc_slot` across block boundary, execute
    // LoadEncodedScalar and StoreEncodedScalar.
    let block1 = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: vec![
            mk(
                5,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[desc_ptr, loaded_ptr],
            ),
            mk(
                6,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                load64_key,
                load64_row,
                &[desc_ptr, loaded_codec],
            ),
            mk(
                7,
                SelectedInstructionKind::LoadEncodedScalar,
                load_enc_key,
                load_enc_row,
                &[loaded_ptr, loaded_codec, c0, c1, c2, loaded_val],
            ),
            mk(
                8,
                SelectedInstructionKind::StoreEncodedScalar,
                store_enc_key,
                store_enc_row,
                &[loaded_ptr, loaded_codec, loaded_val, c3, c4, c5],
            ),
        ],
        terminator: SelectedTerminator::Return {
            instruction: mk(
                9,
                SelectedInstructionKind::ReturnUnit,
                ret_key,
                ret_row,
                &[],
            ),
            psi_return_edge: EdgeId::new(2).unwrap(),
        },
    };

    let mut vregs = vec![
        VirtualRegister {
            id: target_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: desc_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: codec_const,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: loaded_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(5),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: loaded_codec,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(6),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: c0,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(7),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: c1,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(7),
                operand: 3,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: c2,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(7),
                operand: 4,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: loaded_val,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(7),
                operand: 5,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: c3,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(8),
                operand: 3,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: c4,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(8),
                operand: 4,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: c5,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(8),
                operand: 5,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    vregs.extend(extra_vregs);

    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: desc_slot,
            byte_size: 16,
            alignment: 8,
        }],
        vregs,
        Vec::new(),
        SelectedInstructionId(9),
        ret_key,
    );
    func.blocks = SelectedBlocks::from(vec![block0, block1]);

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let all_kinds: Vec<_> = func
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter().map(|i| i.kind))
        .collect();
    assert!(
        !all_kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::LoadEncodedScalar
                | SelectedInstructionKind::StoreEncodedScalar
        )),
        "expected cross-block LoadEncodedScalar/StoreEncodedScalar to specialize to direct Load32/SignExtendI32/Store(4), got {all_kinds:?}"
    );
    assert_eq!(
        all_kinds,
        vec![
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
        ],
        "expected cross-block descriptor load/store to collapse to direct Load32 + Store(4)"
    );
}

#[test]
fn x86_64_folds_address_offset_into_wide_packed_loads_and_stores() {
    use SelectedInstructionKind as Kind;
    for (load, store, expected_load, expected_store) in [
        (
            Kind::PackedLoad256 { byte_offset: 0 },
            Kind::PackedStore256 { byte_offset: 32 },
            Kind::PackedLoad256 { byte_offset: 32 },
            Kind::PackedStore256 { byte_offset: 96 },
        ),
        (
            Kind::PackedLoad512 { byte_offset: 32 },
            Kind::PackedStore512 { byte_offset: 33 },
            Kind::PackedLoad512 { byte_offset: 64 },
            Kind::PackedStore512 { byte_offset: 97 },
        ),
    ] {
        check_wide_address_fold(load, store, expected_load, expected_store);
    }
}

fn check_wide_address_fold(
    load: SelectedInstructionKind,
    store: SelectedInstructionKind,
    expected_load: SelectedInstructionKind,
    expected_store: SelectedInstructionKind,
) {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let addr_off_key = keys.address_offset.unwrap();
    let addr_off_row = env.constraint(addr_off_key).unwrap();
    let (load_key, store_key) = if matches!(load, SelectedInstructionKind::PackedLoad512 { .. }) {
        (
            keys.packed_load_512.unwrap(),
            keys.packed_store_512.unwrap(),
        )
    } else {
        (
            keys.packed_load_256.unwrap(),
            keys.packed_store_256.unwrap(),
        )
    };
    let load_row = env.constraint(load_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let ret_key = keys.return_unit;
    let gpr_class = addr_off_row.operands[0].class;
    let vector_class = load_row.operands[1].class;

    let base_ptr = VirtualRegisterId(0);
    let ptr_load = VirtualRegisterId(1);
    let ptr_store = VirtualRegisterId(2);
    let vec_val = VirtualRegisterId(3);
    let carrier_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              key: register_model::RegisterConstraintKey,
              row: &register_model::RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: make_operands(row, ops),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let vregs = vec![
        VirtualRegister {
            id: base_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ptr_load,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ptr_store,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(2),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_val,
            scalar_type: carrier_type,
            class: vector_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::AddressOffset { byte_offset: 32 },
            addr_off_key,
            addr_off_row,
            &[base_ptr, ptr_load],
        ),
        mk(1, load, load_key, load_row, &[ptr_load, vec_val]),
        mk(
            2,
            SelectedInstructionKind::AddressOffset { byte_offset: 64 },
            addr_off_key,
            addr_off_row,
            &[base_ptr, ptr_store],
        ),
        mk(3, store, store_key, store_row, &[ptr_store, vec_val]),
    ];

    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(4), ret_key);
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds,
        vec![
            expected_load,
            expected_store,
            SelectedInstructionKind::VZeroUpper,
        ],
        "expected AddressOffset to fold directly into both wide accesses"
    );
    assert_eq!(
        func.blocks[0].instructions[0].operands[0].virtual_register,
        base_ptr
    );
    assert_eq!(
        func.blocks[0].instructions[1].operands[0].virtual_register,
        base_ptr
    );
}

#[test]
fn x86_64_folds_indexed_store_and_other_slots_despite_shared_operation_address_local() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    let add_key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::WrappingAddI64)
        .unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let store_key = keys.store.unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let ret_key = keys.return_unit;
    let gpr_class = fa_row.operands[0].class;

    let shared_op = semantic_vocabulary::OperationId::new(42).unwrap();
    let slot_a = LocalStorageSlotId::Structural {
        operation: shared_op,
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };
    let slot_b = LocalStorageSlotId::Structural {
        operation: shared_op,
        place: semantic_vocabulary::PlaceId::new(2).unwrap(),
    };
    let base_ptr = VirtualRegisterId(0);
    let idx = VirtualRegisterId(1);
    let val = VirtualRegisterId(2);
    let addr_a = VirtualRegisterId(3);
    let addr_b = VirtualRegisterId(4);
    let indexed_ptr = VirtualRegisterId(5);

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              key: register_model::RegisterConstraintKey,
              row: &register_model::RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: make_operands(row, ops),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![shared_op],
                ..selected_instructions::SelectedInstructionProvenanceData::default()
            },
        ),
    };

    let vregs = vec![
        VirtualRegister {
            id: base_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: idx,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: val,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(3).unwrap(),
                parameter_index: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: addr_a,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: addr_b,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(2),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: indexed_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(4),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[addr_a],
        ),
        mk(
            1,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[addr_a, val],
        ),
        mk(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[addr_b],
        ),
        mk(
            3,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[addr_b, val],
        ),
        mk(
            4,
            SelectedInstructionKind::WrappingAddI64,
            add_key,
            add_row,
            &[base_ptr, idx, indexed_ptr],
        ),
        mk(
            5,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            store_key,
            store_row,
            &[indexed_ptr, val],
        ),
    ];

    let mut func = base_function(
        vec![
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
        ],
        vregs,
        insts,
        SelectedInstructionId(6),
        ret_key,
    );
    // Simulate a function with calls and an AddressLocal on `slot_a` sharing `shared_op`
    // (as happens for instructions originating from an inlined callee).
    func.calls
        .push(selected_instructions::SelectedCallContract {
            instruction: SelectedInstructionId(6),
            owner: target_vocabulary::CallSiteOwner::Operation(shared_op),
            call: target_vocabulary::LegalizedScalarCall {
                suspension_crossing: None,
                descriptor_origins: Vec::new(),
                access_bindings: Vec::new(),
                source: target_vocabulary::NativeCallOrigin::Authored,
                target: target_vocabulary::NativeCallTarget::Machine(MachineId::new(2).unwrap()),
                call_plan: calling_conventions::CallPlan {
                    policy: calling_conventions::CallingPolicy::SystemVAMD64,
                    parameters: Vec::new(),
                    result: None,
                    callback_materializations: Vec::new(),
                    ordinary_clobbers: Default::default(),
                    stack_alignment: 16,
                    shadow_bytes: 0,
                    entry_control: calling_conventions::EntryControl::CallReturn,
                },
                arguments: Vec::new(),
                result_placement: None,
                structural_result: None,
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
            effect: operation_evidence::provenance::EffectLink {
                input: 0,
                output: 1,
            },
            ownership: Vec::new(),
            inline_path: selected_instructions::InlineCallPath::default().through(
                MachineId::new(3).unwrap(),
                shared_op,
                &Default::default(),
            ),
        });
    func.memory_accesses
        .push(selected_instructions::SelectedMemoryAccess {
            instruction: SelectedInstructionId(0),
            origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(shared_op),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            byte_offset: 0,
            byte_count: 8,
            role: SelectedMemoryAccessRole::AddressLocal { slot: slot_a },
        });

    super::super::address_mode_fold::fold_load_store_addressing_modes(
        &mut func,
        &env,
        &keys,
        gpr_class,
        |_| false,
    );

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 0,
            },
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 0,
            },
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 0,
            },
            SelectedInstructionKind::WrappingAddI64,
            SelectedInstructionKind::StoreIndexed {
                byte_offset: 0,
                byte_size: 4,
                scale: 1,
            },
        ],
        "expected slot_a to remain protected while slot_b folds to Store64 and indexed store folds to StoreIndexed"
    );
}

#[test]
fn vec256_promotion_escaped_direct_store_invalidates_external_vector_cache() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let frame_key = keys.frame_address.unwrap();
    let load256_key = keys.packed_load_256.unwrap();
    let store64_key = keys.store64.unwrap();
    let mat_key = keys.materialize_i64;
    let ret_key = keys.return_unit;

    let frame_row = env.constraint(frame_key).unwrap();
    let load256_row = env.constraint(load256_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let mat_row = env.constraint(mat_key).unwrap();
    let gpr_class = frame_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;
    let vec256_ty = super::super::vec256_promotion::packed_vec256_scalar_type();

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              vregs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    // Escape `slot` via an unrecognized `StoreIndexed` or oversized `Boundary` slot so
    // `ptr` is NOT in `ptr_origin` and `PackedLoad256(ptr)` enters `external_vectors`.
    let escaped_slot = LocalStorageSlotId::Boundary {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
    };
    let ptr = VirtualRegisterId(0);
    let val = VirtualRegisterId(1);
    let scratch_gpr = VirtualRegisterId(2);
    let vec_first = VirtualRegisterId(3);
    let vec_second = VirtualRegisterId(4);
    let store_ops = if store64_row.operands.len() == 2 {
        vec![val, scratch_gpr]
    } else {
        vec![val]
    };

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(escaped_slot),
                byte_offset: 0,
            },
            frame_key,
            frame_row,
            &[ptr],
        ),
        mk(
            1,
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(0x1234),
            },
            mat_key,
            mat_row,
            &[val],
        ),
        mk(
            2,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[ptr, vec_first],
        ),
        mk(
            3,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(escaped_slot),
                byte_offset: 0,
            },
            store64_key,
            store64_row,
            &store_ops,
        ),
        mk(
            4,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[ptr, vec_second],
        ),
    ];

    let vregs = vec![
        VirtualRegister {
            id: ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: val,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: scratch_gpr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(3),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_first,
            scalar_type: vec256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(2),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_second,
            scalar_type: vec256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(4),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: escaped_slot,
            byte_size: 32,
            alignment: 32,
        }],
        vregs,
        insts,
        SelectedInstructionId(5),
        ret_key,
    );

    let mut slot_sizes = super::super::SlotMap::new();
    slot_sizes.insert(escaped_slot, 32);
    let multi_def = super::super::VregSet::new();
    let mut next_inst = 10u32;
    let mut next_vreg = 10u32;
    let mut next_val = 10u64;
    let mut budget = super::super::VectorParameterBudget::for_fixture(&func, &env);
    let mut mem_delete = super::super::InstSet::new();

    super::super::vec256_promotion::promote_wide_vectors::<4>(
        &mut func,
        &env,
        &keys,
        &slot_sizes,
        &multi_def,
        &mut next_inst,
        &mut next_vreg,
        &mut next_val,
        &mut budget,
        &mut mem_delete,
    )
    .unwrap();

    let second_load = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.id == SelectedInstructionId(4))
        .unwrap();
    assert_eq!(
        second_load.kind,
        SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
        "direct Store64 to an escaped local slot must invalidate external_vectors"
    );
}

#[test]
fn vec256_promotion_splat_run_extension_invalidates_overlapping_slot_vectors() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let frame_key = keys.frame_address.unwrap();
    let load256_key = keys.packed_load_256.unwrap();
    let store32_frame_key = keys.store32_frame.unwrap();
    let mat_key = keys.materialize_i64;
    let ret_key = keys.return_unit;

    let frame_row = env.constraint(frame_key).unwrap();
    let load256_row = env.constraint(load256_key).unwrap();
    let store32_row = env.constraint(store32_frame_key).unwrap();
    let mat_row = env.constraint(mat_key).unwrap();
    let gpr_class = frame_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;
    let vec256_ty = super::super::vec256_promotion::packed_vec256_scalar_type();

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              vregs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };
    let ptr = VirtualRegisterId(0);
    let val = VirtualRegisterId(1);
    let scratch_a = VirtualRegisterId(2);
    let scratch_b = VirtualRegisterId(3);
    let vec_cached = VirtualRegisterId(4);
    let vec_after_write = VirtualRegisterId(5);
    let store_a_ops = if store32_row.operands.len() == 2 {
        vec![val, scratch_a]
    } else {
        vec![val]
    };
    let store_b_ops = if store32_row.operands.len() == 2 {
        vec![val, scratch_b]
    } else {
        vec![val]
    };

    // 1. Store32 at offset 0 starts a splat run covering [0, 32).
    // 2. PackedLoad256 at offset 16 caches `(slot, 16) -> vec_cached`.
    // 3. Store32 at offset 16 extends the splat run (still incomplete) AND overwrites [16, 20).
    // 4. PackedLoad256 at offset 16 MUST NOT forward stale `vec_cached`!
    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            frame_key,
            frame_row,
            &[ptr],
        ),
        mk(
            1,
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(7),
            },
            mat_key,
            mat_row,
            &[val],
        ),
        mk(
            2,
            SelectedInstructionKind::Store32Frame {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            store32_frame_key,
            store32_row,
            &store_a_ops,
        ),
        mk(
            3,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 16 },
            load256_key,
            load256_row,
            &[ptr, vec_cached],
        ),
        mk(
            4,
            SelectedInstructionKind::Store32Frame {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 16,
            },
            store32_frame_key,
            store32_row,
            &store_b_ops,
        ),
        mk(
            5,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 16 },
            load256_key,
            load256_row,
            &[ptr, vec_after_write],
        ),
    ];

    let vregs = vec![
        VirtualRegister {
            id: ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: val,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: scratch_a,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(2),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: scratch_b,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(4),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_cached,
            scalar_type: vec256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(3),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_after_write,
            scalar_type: vec256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(5),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 48,
            alignment: 32,
        }],
        vregs,
        insts,
        SelectedInstructionId(6),
        ret_key,
    );

    let mut slot_sizes = super::super::SlotMap::new();
    slot_sizes.insert(slot, 48);
    let multi_def = super::super::VregSet::new();
    let mut next_inst = 10u32;
    let mut next_vreg = 10u32;
    let mut next_val = 10u64;
    let mut budget = super::super::VectorParameterBudget::for_fixture(&func, &env);
    let mut mem_delete = super::super::InstSet::new();

    super::super::vec256_promotion::promote_wide_vectors::<4>(
        &mut func,
        &env,
        &keys,
        &slot_sizes,
        &multi_def,
        &mut next_inst,
        &mut next_vreg,
        &mut next_val,
        &mut budget,
        &mut mem_delete,
    )
    .unwrap();

    let after_load = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.id == SelectedInstructionId(5))
        .unwrap();
    assert_eq!(
        after_load.kind,
        SelectedInstructionKind::PackedLoad256 { byte_offset: 16 },
        "extending a partial splat run must invalidate overlapping slot_vectors"
    );
}

#[test]
fn vec256_promotion_preserves_obligation_bearing_packed_load256() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let load256_key = keys.packed_load_256.unwrap();
    let ret_key = keys.return_unit;

    let load256_row = env.constraint(load256_key).unwrap();
    let gpr_class = load256_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;
    let vec256_ty = super::super::vec256_promotion::packed_vec256_scalar_type();

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              vregs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let ext_ptr = VirtualRegisterId(0);
    let vec_first = VirtualRegisterId(1);
    let vec_second = VirtualRegisterId(2);
    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[ext_ptr, vec_first],
        ),
        mk(
            1,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[ext_ptr, vec_second],
        ),
    ];
    let vregs = vec![
        VirtualRegister {
            id: ext_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_first,
            scalar_type: vec256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_second,
            scalar_type: vec256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mut func = base_function(Vec::new(), vregs, insts, SelectedInstructionId(2), ret_key);
    std::sync::Arc::make_mut(&mut func.contracts)
        .memory_accesses
        .push(selected_instructions::SelectedMemoryAccess {
            instruction: SelectedInstructionId(1),
            origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(
                semantic_vocabulary::OperationId::new(1).unwrap(),
            ),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            byte_offset: 0,
            byte_count: 32,
            role: SelectedMemoryAccessRole::ReadByteSpan {
                length: ValueId::new(2).unwrap(),
                obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [1; 32],
                ),
            },
        });

    let slot_sizes = super::super::SlotMap::new();
    let multi_def = super::super::VregSet::new();
    let mut next_inst = 10u32;
    let mut next_vreg = 10u32;
    let mut next_val = 10u64;
    let mut budget = super::super::VectorParameterBudget::for_fixture(&func, &env);
    let mut mem_delete = super::super::InstSet::new();

    super::super::vec256_promotion::promote_wide_vectors::<4>(
        &mut func,
        &env,
        &keys,
        &slot_sizes,
        &multi_def,
        &mut next_inst,
        &mut next_vreg,
        &mut next_val,
        &mut budget,
        &mut mem_delete,
    )
    .unwrap();

    let second = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.id == SelectedInstructionId(1))
        .unwrap();
    assert_eq!(
        second.kind,
        SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
        "obligation-bearing PackedLoad256 must not be replaced by PackedCopy256Reg"
    );
    assert!(
        !mem_delete.contains(&SelectedInstructionId(1)),
        "obligation-bearing PackedLoad256 must not be queued for memory_access deletion"
    );
}

#[test]
fn vec256_promotion_hoists_synthesized_frame_address_before_live_flag_producer() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let frame_key = keys.frame_address.unwrap();
    let load256_key = keys.packed_load_256.unwrap();
    let store256_key = keys.packed_store_256.unwrap();
    let cmp_key = keys.compare_i64;
    let cond_br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let frame_row = env.constraint(frame_key).unwrap();
    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let cmp_row = env.constraint(cmp_key).unwrap();
    let cond_br_row = env.constraint(cond_br_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();
    let gpr_class = frame_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;
    let vec256_ty = super::super::vec256_promotion::packed_vec256_scalar_type();
    let flag_units = env
        .physical()
        .model()
        .view_named("condition_flags")
        .unwrap()
        .units
        .as_slice();

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              vregs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };
    let lhs = VirtualRegisterId(0);
    let rhs = VirtualRegisterId(1);
    let ptr = VirtualRegisterId(2);
    let vec_in = VirtualRegisterId(3);
    let vec_out = VirtualRegisterId(4);

    // Block 0 (entry): CompareI64(lhs, rhs) -> ConditionalBranch(taken=B1, fallthrough=B2)
    //   B0 does NOT have `slot` in `slot_vectors` OR `local_addr`, so promoting `slot` on
    //   B1 (which has 2 predecessors: B0 and B1 backedge) forces B0 to synthesize a
    //   `FrameAddress(slot)` + `PackedLoad256` at end-of-block while `RFLAGS` is live!
    // Block 1 (loop header): FrameAddress(slot), PackedLoad256, PackedStore256,
    //   CompareI64 -> ConditionalBranch(taken=B1, fallthrough=B2)
    // Block 2 (exit): ReturnUnit
    let b0 = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![mk(
            0,
            SelectedInstructionKind::CompareI64,
            cmp_key,
            cmp_row,
            &[lhs, rhs],
        )],
        terminator: SelectedTerminator::ConditionalBranch {
            instruction: mk(
                1,
                SelectedInstructionKind::ConditionalBranchNonZero,
                cond_br_key,
                cond_br_row,
                &[],
            ),
            when_nonzero: selected_instructions::SelectedSuccessor {
                block: SelectedBlockId(1),
                psi_edge: Some(EdgeId::new(1).unwrap()),
                source_target: BlockId::new(2).unwrap(),
                role: SelectedSuccessorRole::Semantic,
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_zero: selected_instructions::SelectedSuccessor {
                block: SelectedBlockId(2),
                psi_edge: Some(EdgeId::new(2).unwrap()),
                source_target: BlockId::new(3).unwrap(),
                role: SelectedSuccessorRole::Semantic,
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    };
    let b1 = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: vec![
            mk(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[ptr],
            ),
            mk(
                3,
                SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                load256_key,
                load256_row,
                &[ptr, vec_in],
            ),
            mk(
                4,
                SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                store256_key,
                store256_row,
                &[ptr, vec_in],
            ),
            mk(
                5,
                SelectedInstructionKind::CompareI64,
                cmp_key,
                cmp_row,
                &[lhs, rhs],
            ),
        ],
        terminator: SelectedTerminator::ConditionalBranch {
            instruction: mk(
                6,
                SelectedInstructionKind::ConditionalBranchNonZero,
                cond_br_key,
                cond_br_row,
                &[],
            ),
            when_nonzero: selected_instructions::SelectedSuccessor {
                block: SelectedBlockId(1),
                psi_edge: Some(EdgeId::new(3).unwrap()),
                source_target: BlockId::new(2).unwrap(),
                role: SelectedSuccessorRole::Semantic,
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_zero: selected_instructions::SelectedSuccessor {
                block: SelectedBlockId(2),
                psi_edge: Some(EdgeId::new(4).unwrap()),
                source_target: BlockId::new(3).unwrap(),
                role: SelectedSuccessorRole::Semantic,
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    };
    let b2 = SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: vec![mk(
            7,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[ptr, vec_out],
        )],
        terminator: SelectedTerminator::Return {
            instruction: mk(
                8,
                SelectedInstructionKind::ReturnUnit,
                ret_key,
                ret_row,
                &[],
            ),
            psi_return_edge: EdgeId::new(5).unwrap(),
        },
    };
    let vregs = vec![
        VirtualRegister {
            id: lhs,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: rhs,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(2),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_in,
            scalar_type: vec256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(3),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec_out,
            scalar_type: vec256_ty,
            class: vec256_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(7),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 32,
                alignment: 32,
            }],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![b0, b1, b2].into(),
    };

    let mut slot_sizes = super::super::SlotMap::new();
    slot_sizes.insert(slot, 32);
    let multi_def = super::super::VregSet::new();
    let mut next_inst = 20u32;
    let mut next_vreg = 20u32;
    let mut next_val = 20u64;
    let mut budget = super::super::VectorParameterBudget::for_fixture(&func, &env);
    let mut mem_delete = super::super::InstSet::new();

    super::super::vec256_promotion::promote_wide_vectors::<4>(
        &mut func,
        &env,
        &keys,
        &slot_sizes,
        &multi_def,
        &mut next_inst,
        &mut next_vreg,
        &mut next_val,
        &mut budget,
        &mut mem_delete,
    )
    .unwrap();

    // B0 must have synthesized FrameAddress BEFORE CompareI64 so nothing clobbers
    // live condition flags between CompareI64 and ConditionalBranchNonZero.
    let cmp_pos = func.blocks[0]
        .instructions
        .iter()
        .position(|i| i.kind == SelectedInstructionKind::CompareI64)
        .expect("B0 keeps CompareI64");
    let frame_pos = func.blocks[0]
        .instructions
        .iter()
        .position(|i| matches!(i.kind, SelectedInstructionKind::FrameAddress { .. }))
        .expect("B0 synthesized FrameAddress for promoted BlockParameter");
    assert!(
        frame_pos < cmp_pos,
        "synthesized FrameAddress (pos {frame_pos}) must be hoisted before CompareI64 (pos {cmp_pos})"
    );
    for inst in &func.blocks[0].instructions[cmp_pos + 1..] {
        assert!(
            !inst
                .clobbers
                .iter()
                .chain(&inst.implicit_defs)
                .any(|u| flag_units.contains(u)),
            "instruction {:?} after CompareI64 must not clobber live condition_flags",
            inst.kind
        );
    }
}

#[test]
fn scalar_float_promotion_preserves_obligation_reads_and_gpr_used_load_provenance() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let packed_keys = super::super::PackedRegKeys::from_keys(&keys, &env).unwrap();
    let fa_key = keys.frame_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let load32_key = keys.load32.unwrap();
    let b2f32_key = keys.bits_to_float32.unwrap();
    let cmp0_key = keys.compare_i64_zero;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let load32_row = env.constraint(load32_key).unwrap();
    let b2f32_row = env.constraint(b2f32_key).unwrap();
    let cmp0_row = env.constraint(cmp0_key).unwrap();
    let gpr_class = fa_row.operands[0].class;
    let vec128_class = load128_row.operands[1].class;
    let u128_ty = super::super::packed_vector_scalar_type();

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              vregs: &[VirtualRegisterId],
              provenance: SelectedInstructionProvenance| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance,
    };

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let ext_ptr = VirtualRegisterId(0);
    let p_slot = VirtualRegisterId(1);
    let v_in = VirtualRegisterId(2);
    let g_obl = VirtualRegisterId(3);
    let x_obl = VirtualRegisterId(4);
    let g_shared = VirtualRegisterId(5);
    let x_shared = VirtualRegisterId(6);

    let op_shared = semantic_vocabulary::OperationId::new(42).unwrap();
    let mut shared_prov = SelectedInstructionProvenance::default();
    shared_prov.operations.push(op_shared);

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[p_slot],
            SelectedInstructionProvenance::default(),
        ),
        mk(
            1,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load128_key,
            load128_row,
            &[ext_ptr, v_in],
            SelectedInstructionProvenance::default(),
        ),
        mk(
            2,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            store128_key,
            store128_row,
            &[p_slot, v_in],
            SelectedInstructionProvenance::default(),
        ),
        // Obligation-bearing Load32 right after PackedStore128 to local slot:
        // must NOT forward lane 0 from `local_vec128_stores` or fold into `pending_loads`.
        mk(
            3,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            load32_key,
            load32_row,
            &[p_slot, g_obl],
            SelectedInstructionProvenance::default(),
        ),
        mk(
            4,
            SelectedInstructionKind::BitsToFloat32,
            b2f32_key,
            b2f32_row,
            &[g_obl, x_obl],
            SelectedInstructionProvenance::default(),
        ),
        // Load32 with non-empty provenance whose GPR result is used by BOTH BitsToFloat32
        // and CompareI64Zero: must NOT steal provenance from Load32 or emit PackedLoad32ZeroExtend.
        mk(
            5,
            SelectedInstructionKind::Load32 { byte_offset: 16 },
            load32_key,
            load32_row,
            &[ext_ptr, g_shared],
            shared_prov,
        ),
        mk(
            6,
            SelectedInstructionKind::BitsToFloat32,
            b2f32_key,
            b2f32_row,
            &[g_shared, x_shared],
            SelectedInstructionProvenance::default(),
        ),
        mk(
            7,
            SelectedInstructionKind::CompareI64Zero,
            cmp0_key,
            cmp0_row,
            &[g_shared],
            SelectedInstructionProvenance::default(),
        ),
    ];

    let vregs = vec![
        VirtualRegister {
            id: ext_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(p_slot, gpr_class, SelectedInstructionId(0), 0),
        VirtualRegister {
            id: v_in,
            scalar_type: u128_ty,
            class: vec128_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(g_obl, gpr_class, SelectedInstructionId(3), 1),
        VirtualRegister {
            id: x_obl,
            scalar_type: u128_ty,
            class: vec128_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(4),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(g_shared, gpr_class, SelectedInstructionId(5), 1),
        VirtualRegister {
            id: x_shared,
            scalar_type: u128_ty,
            class: vec128_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(6),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 16,
        }],
        vregs,
        insts,
        SelectedInstructionId(8),
        ret_key,
    );
    std::sync::Arc::make_mut(&mut func.contracts)
        .memory_accesses
        .push(selected_instructions::SelectedMemoryAccess {
            instruction: SelectedInstructionId(3),
            origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(
                semantic_vocabulary::OperationId::new(10).unwrap(),
            ),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            byte_offset: 0,
            byte_count: 4,
            role: SelectedMemoryAccessRole::ReadByteSpan {
                length: ValueId::new(1).unwrap(),
                obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [1; 32],
                ),
            },
        });

    let mut next_inst = 20u32;
    let mut next_vreg = 20u32;
    let mut next_val = 20u64;
    let mut budget = super::super::VectorParameterBudget::for_fixture(&func, &env);
    let mut folded_groups = Vec::new();
    super::super::scalar_float_promotion::promote_scalar_floats(
        &mut func,
        &env,
        &keys,
        &packed_keys,
        vec128_class,
        |s| s == slot,
        |_| false,
        &mut next_inst,
        &mut next_vreg,
        &mut next_val,
        &mut budget,
        &mut folded_groups,
    );

    let b2f_obl = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.id == SelectedInstructionId(4))
        .unwrap();
    assert_eq!(
        b2f_obl.kind,
        SelectedInstructionKind::BitsToFloat32,
        "obligation-bearing Load32 must not be forwarded from local_vec128_stores or pending_loads"
    );
    let shared_load = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.id == SelectedInstructionId(5))
        .unwrap();
    assert_eq!(
        shared_load.provenance.operations,
        vec![op_shared],
        "Load32 surviving for non-float CompareI64Zero must keep its provenance intact"
    );
    let b2f_shared = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.id == SelectedInstructionId(6))
        .unwrap();
    assert_eq!(
        b2f_shared.kind,
        SelectedInstructionKind::BitsToFloat32,
        "Load32 with provenance and non-float GPR use must not be folded into PackedLoad32ZeroExtend"
    );
    assert!(folded_groups.is_empty());
}

#[test]
fn scalar_float_promotion_retires_pending_load_aliases_across_copy_i64() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let packed_keys = super::super::PackedRegKeys::from_keys(&keys, &env).unwrap();
    let load32_key = keys.load32.unwrap();
    let copy_key = keys.copy_i64;
    let b2f32_key = keys.bits_to_float32.unwrap();
    let ret_key = keys.return_unit;

    let load32_row = env.constraint(load32_key).unwrap();
    let copy_row = env.constraint(copy_key).unwrap();
    let b2f32_row = env.constraint(b2f32_key).unwrap();
    let gpr_class = copy_row.operands[0].class;
    let vec128_class = b2f32_row.operands[1].class;
    let u128_ty = super::super::packed_vector_scalar_type();

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              vregs: &[VirtualRegisterId],
              provenance: SelectedInstructionProvenance| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance,
    };

    let ext_ptr = VirtualRegisterId(0);
    let g0 = VirtualRegisterId(1);
    let g1 = VirtualRegisterId(2);
    let x0 = VirtualRegisterId(3);
    let x1 = VirtualRegisterId(4);

    let op_load = semantic_vocabulary::OperationId::new(7).unwrap();
    let mut load_prov = SelectedInstructionProvenance::default();
    load_prov.operations.push(op_load);

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            load32_key,
            load32_row,
            &[ext_ptr, g0],
            load_prov,
        ),
        mk(
            1,
            SelectedInstructionKind::CopyI64,
            copy_key,
            copy_row,
            &[g0, g1],
            SelectedInstructionProvenance::default(),
        ),
        mk(
            2,
            SelectedInstructionKind::BitsToFloat32,
            b2f32_key,
            b2f32_row,
            &[g0, x0],
            SelectedInstructionProvenance::default(),
        ),
        mk(
            3,
            SelectedInstructionKind::BitsToFloat32,
            b2f32_key,
            b2f32_row,
            &[g1, x1],
            SelectedInstructionProvenance::default(),
        ),
    ];
    let vregs = vec![
        VirtualRegister {
            id: ext_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(g0, gpr_class, SelectedInstructionId(0), 1),
        make_vreg(g1, gpr_class, SelectedInstructionId(1), 1),
        VirtualRegister {
            id: x0,
            scalar_type: u128_ty,
            class: vec128_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(2),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: x1,
            scalar_type: u128_ty,
            class: vec128_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(3),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mut func = base_function(Vec::new(), vregs, insts, SelectedInstructionId(4), ret_key);
    let mut next_inst = 10u32;
    let mut next_vreg = 10u32;
    let mut next_val = 10u64;
    let mut budget = super::super::VectorParameterBudget::for_fixture(&func, &env);
    let mut folded_groups = Vec::new();
    super::super::scalar_float_promotion::promote_scalar_floats(
        &mut func,
        &env,
        &keys,
        &packed_keys,
        vec128_class,
        |_| false,
        |_| false,
        &mut next_inst,
        &mut next_vreg,
        &mut next_val,
        &mut budget,
        &mut folded_groups,
    );

    assert_eq!(
        folded_groups.len(),
        1,
        "pending load copied via CopyI64 must only be folded once"
    );
    let inst2 = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.id == SelectedInstructionId(2))
        .unwrap();
    assert_eq!(
        inst2.kind,
        SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 0 }
    );
    assert_eq!(inst2.provenance.operations, vec![op_load]);
    let inst3 = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.id == SelectedInstructionId(3))
        .unwrap();
    assert_eq!(
        inst3.kind,
        SelectedInstructionKind::PackedCopy128Reg,
        "CopyI64 alias must reuse folded PackedLoad32ZeroExtend via PackedCopy128Reg instead of emitting a duplicate load"
    );
    assert_eq!(inst3.operands[0].virtual_register, x0);
}

#[test]
fn scalar_float_promotion_invalidates_indexed_local_pending_load_on_store() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let packed_keys = super::super::PackedRegKeys::from_keys(&keys, &env).unwrap();
    let fa_key = keys.frame_address.unwrap();
    let load32_idx_key = keys.scaled_indexed_load.unwrap();
    let store_key = keys.store.unwrap();
    let b2f32_key = keys.bits_to_float32.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load32_idx_row = env.constraint(load32_idx_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let b2f32_row = env.constraint(b2f32_key).unwrap();
    let load128_row = env.constraint(packed_keys.load_128).unwrap();
    let gpr_class = fa_row.operands[0].class;
    let f64_class = b2f32_row.operands[1].class;
    let vec128_class = load128_row.operands[1].class;

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              vregs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let idx_v = VirtualRegisterId(0);
    let new_val = VirtualRegisterId(1);
    let p_slot = VirtualRegisterId(2);
    let g_loaded = VirtualRegisterId(3);
    let f_dst = VirtualRegisterId(4);

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[p_slot],
        ),
        // Indexed load from local slot before overwriting store.
        mk(
            1,
            SelectedInstructionKind::Load32Indexed,
            load32_idx_key,
            load32_idx_row,
            &[p_slot, idx_v, g_loaded],
        ),
        // Overwrites local slot; MUST invalidate pending indexed load on `slot`.
        mk(
            2,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            store_key,
            store_row,
            &[p_slot, new_val],
        ),
        mk(
            3,
            SelectedInstructionKind::BitsToFloat32,
            b2f32_key,
            b2f32_row,
            &[g_loaded, f_dst],
        ),
    ];
    let vregs = vec![
        VirtualRegister {
            id: idx_v,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: new_val,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(p_slot, gpr_class, SelectedInstructionId(0), 0),
        make_vreg(g_loaded, gpr_class, SelectedInstructionId(1), 2),
        VirtualRegister {
            id: f_dst,
            scalar_type: ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary64),
            class: f64_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(3),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 16,
        }],
        vregs,
        insts,
        SelectedInstructionId(4),
        ret_key,
    );
    let mut next_inst = 10u32;
    let mut next_vreg = 10u32;
    let mut next_val = 10u64;
    let mut budget = super::super::VectorParameterBudget::for_fixture(&func, &env);
    let mut folded_groups = Vec::new();
    super::super::scalar_float_promotion::promote_scalar_floats(
        &mut func,
        &env,
        &keys,
        &packed_keys,
        vec128_class,
        |s| s == slot,
        |_| false,
        &mut next_inst,
        &mut next_vreg,
        &mut next_val,
        &mut budget,
        &mut folded_groups,
    );

    assert!(
        folded_groups.is_empty(),
        "indexed pending load on local slot must be invalidated by intervening Store to that slot"
    );
    let b2f = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.id == SelectedInstructionId(3))
        .unwrap();
    assert_eq!(
        b2f.kind,
        SelectedInstructionKind::BitsToFloat32,
        "BitsToFloat32 must not re-load from local slot after overwriting Store"
    );
}

#[test]
fn vec256_promotion_preserves_inlined_obligations_and_flushes_overlapping_edge_loads() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let Some(load256_key) = keys.packed_load_256 else {
        return;
    };
    let Some(store256_key) = keys.packed_store_256 else {
        return;
    };
    let Some(frame_addr_key) = keys.frame_address else {
        return;
    };
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;

    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let frame_addr_row = env.constraint(frame_addr_key).unwrap();
    let jump_row = env.constraint(jump_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();
    let gpr_class = load256_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;
    let vec256_ty = super::super::vec256_promotion::packed_vec256_scalar_type();

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              vregs: &[VirtualRegisterId],
              provenance: SelectedInstructionProvenance| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance,
    };

    // Part 1: PackedLoad256 carrying inlined_obligations must not be replaced by PackedCopy256Reg,
    // while its clean positive twin IS replaced.
    for with_inlined_obligation in [false, true] {
        let ext_ptr = VirtualRegisterId(0);
        let vec_first = VirtualRegisterId(1);
        let vec_second = VirtualRegisterId(2);
        let mut second_prov = SelectedInstructionProvenance::default();
        if with_inlined_obligation {
            second_prov.push_inlined_obligation(
                semantic_vocabulary::MachineId::new(2).unwrap(),
                semantic_vocabulary::ObligationId::new(1).unwrap(),
            );
        }
        let insts = vec![
            mk(
                0,
                SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                load256_key,
                load256_row,
                &[ext_ptr, vec_first],
                SelectedInstructionProvenance::default(),
            ),
            mk(
                1,
                SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                load256_key,
                load256_row,
                &[ext_ptr, vec_second],
                second_prov,
            ),
        ];
        let vregs = vec![
            VirtualRegister {
                id: ext_ptr,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: vec_first,
                scalar_type: vec256_ty,
                class: vec256_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: vec_second,
                scalar_type: vec256_ty,
                class: vec256_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let mut func = base_function(Vec::new(), vregs, insts, SelectedInstructionId(2), ret_key);
        let slot_sizes = super::super::SlotMap::new();
        let multi_def = super::super::VregSet::new();
        let mut next_inst = 10u32;
        let mut next_vreg = 10u32;
        let mut next_val = 10u64;
        let mut budget = super::super::VectorParameterBudget::for_fixture(&func, &env);
        let mut mem_delete = super::super::InstSet::new();

        super::super::vec256_promotion::promote_wide_vectors::<4>(
            &mut func,
            &env,
            &keys,
            &slot_sizes,
            &multi_def,
            &mut next_inst,
            &mut next_vreg,
            &mut next_val,
            &mut budget,
            &mut mem_delete,
        )
        .unwrap();

        let second = func.blocks[0]
            .instructions
            .iter()
            .find(|i| i.id == SelectedInstructionId(1))
            .unwrap();
        if with_inlined_obligation {
            assert_eq!(
                second.kind,
                SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                "inlined_obligations PackedLoad256 must not be replaced by PackedCopy256Reg"
            );
            assert!(!mem_delete.contains(&SelectedInstructionId(1)));
        } else {
            assert_eq!(
                second.kind,
                SelectedInstructionKind::PackedCopy256Reg,
                "clean duplicate PackedLoad256 must forward to PackedCopy256Reg"
            );
            assert!(mem_delete.contains(&SelectedInstructionId(1)));
        }
    }

    // Part 2: Overlapping pending chunk `(slot, 0)` (bytes 0..32) must be flushed to stack
    // BEFORE emitting the edge load `PackedLoad256` for successor block parameter `(slot, 16)`
    // (bytes 16..48).
    {
        let slot = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        };
        let b0 = SelectedBlockId(0);
        let b1 = SelectedBlockId(1);
        let b2 = SelectedBlockId(2);
        let b3 = SelectedBlockId(3);
        let sb0 = BlockId::new(1).unwrap();
        let sb1 = BlockId::new(2).unwrap();
        let sb2 = BlockId::new(3).unwrap();
        let sb3 = BlockId::new(4).unwrap();
        let edge01 = EdgeId::new(1).unwrap();
        let edge02 = EdgeId::new(2).unwrap();
        let edge12 = EdgeId::new(3).unwrap();
        let edge23 = EdgeId::new(4).unwrap();
        let edge13 = EdgeId::new(5).unwrap();
        let ret_edge = EdgeId::new(6).unwrap();

        let v_init = VirtualRegisterId(0);
        let v_ptr0 = VirtualRegisterId(1);
        let v_load0 = VirtualRegisterId(2);
        let v_load16 = VirtualRegisterId(3);
        let v_cond = VirtualRegisterId(4);

        let mk_succ = |edge: EdgeId,
                       block: SelectedBlockId,
                       target: BlockId|
         -> selected_instructions::SelectedSuccessor {
            selected_instructions::SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(edge),
                block,
                source_target: target,
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            }
        };

        let cmp_zero_key = keys.compare_i64_zero;
        let cmp_zero_row = env.constraint(cmp_zero_key).unwrap();
        let cond_br_key = keys.conditional_branch;
        let cond_br_row = env.constraint(cond_br_key).unwrap();
        let store_key = keys.store.unwrap();
        let store_row = env.constraint(store_key).unwrap();

        let blocks = SelectedBlocks::from(vec![
            SelectedBlock {
                id: b0,
                origin: SelectedBlockOrigin::Source(sb0),
                instructions: vec![
                    mk(
                        0,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        frame_addr_key,
                        frame_addr_row,
                        &[v_ptr0],
                        SelectedInstructionProvenance::default(),
                    ),
                    mk(
                        1,
                        SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                        store256_key,
                        store256_row,
                        &[v_ptr0, v_init],
                        SelectedInstructionProvenance::default(),
                    ),
                    mk(
                        2,
                        SelectedInstructionKind::CompareI64Zero,
                        cmp_zero_key,
                        cmp_zero_row,
                        &[v_cond],
                        SelectedInstructionProvenance::default(),
                    ),
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: mk(
                        3,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        cond_br_key,
                        cond_br_row,
                        &[],
                        SelectedInstructionProvenance::default(),
                    ),
                    when_nonzero: mk_succ(edge01, b1, sb1),
                    when_zero: mk_succ(edge02, b2, sb2),
                },
            },
            SelectedBlock {
                id: b1,
                origin: SelectedBlockOrigin::Source(sb1),
                instructions: vec![mk(
                    4,
                    SelectedInstructionKind::CompareI64Zero,
                    cmp_zero_key,
                    cmp_zero_row,
                    &[v_cond],
                    SelectedInstructionProvenance::default(),
                )],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: mk(
                        5,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        cond_br_key,
                        cond_br_row,
                        &[],
                        SelectedInstructionProvenance::default(),
                    ),
                    when_nonzero: mk_succ(edge12, b2, sb2),
                    when_zero: mk_succ(edge13, b3, sb3),
                },
            },
            SelectedBlock {
                id: b2,
                origin: SelectedBlockOrigin::Source(sb2),
                instructions: vec![
                    mk(
                        6,
                        SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                        load256_key,
                        load256_row,
                        &[v_ptr0, v_load0],
                        SelectedInstructionProvenance::default(),
                    ),
                    mk(
                        10,
                        SelectedInstructionKind::Store {
                            byte_offset: 32,
                            byte_size: 4,
                        },
                        store_key,
                        store_row,
                        &[v_ptr0, v_cond],
                        SelectedInstructionProvenance::default(),
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: mk(
                        7,
                        SelectedInstructionKind::Jump,
                        jump_key,
                        jump_row,
                        &[],
                        SelectedInstructionProvenance::default(),
                    ),
                    successor: mk_succ(edge23, b3, sb3),
                },
            },
            SelectedBlock {
                id: b3,
                origin: SelectedBlockOrigin::Source(sb3),
                instructions: vec![mk(
                    8,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 16 },
                    load256_key,
                    load256_row,
                    &[v_ptr0, v_load16],
                    SelectedInstructionProvenance::default(),
                )],
                terminator: SelectedTerminator::Return {
                    instruction: mk(
                        9,
                        SelectedInstructionKind::ReturnUnit,
                        ret_key,
                        ret_row,
                        &[],
                        SelectedInstructionProvenance::default(),
                    ),
                    psi_return_edge: ret_edge,
                },
            },
        ]);

        let vregs = vec![
            VirtualRegister {
                id: v_init,
                scalar_type: vec256_ty,
                class: vec256_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_cond,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            make_vreg(v_ptr0, gpr_class, SelectedInstructionId(0), 0),
            VirtualRegister {
                id: v_load0,
                scalar_type: vec256_ty,
                class: vec256_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(6),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_load16,
                scalar_type: vec256_ty,
                class: vec256_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(8),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let mut func = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 48,
                    alignment: 32,
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                structural_block_parameters: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block: b0,
            blocks,
        };

        let mut slot_sizes = super::super::SlotMap::new();
        slot_sizes.insert(slot, 48);
        let multi_def = super::super::VregSet::new();
        let mut next_inst = 20u32;
        let mut next_vreg = 20u32;
        let mut next_val = 20u64;
        let mut budget = super::super::VectorParameterBudget::for_fixture(&func, &env);
        let mut mem_delete = super::super::InstSet::new();

        super::super::vec256_promotion::promote_wide_vectors::<4>(
            &mut func,
            &env,
            &keys,
            &slot_sizes,
            &multi_def,
            &mut next_inst,
            &mut next_vreg,
            &mut next_val,
            &mut budget,
            &mut mem_delete,
        )
        .unwrap();

        let b2_insts = &func.blocks[2].instructions;
        let store0_pos = b2_insts.iter().position(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::PackedStore256 { byte_offset: 0 }
            )
        });
        let load16_pos = b2_insts.iter().position(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::PackedLoad256 { byte_offset: 0 }
            )
        });
        assert!(
            matches!((store0_pos, load16_pos), (Some(s), Some(l)) if s < l),
            "pending overlapping chunk (slot, 0) must be flushed before edge load for (slot, 16); got b2={:?}",
            b2_insts.iter().map(|i| i.kind).collect::<Vec<_>>()
        );
    }
}
