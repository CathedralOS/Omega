// Unit tests for LICM hoisting, pointer origin analysis, and dominator/liveness helpers.

use super::*;
use calling_conventions::{ValueClass, ValuePlacement, ValueShape};
use register_model::RegisterInstructionConstraint;
use selected_instructions::{
    SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
    SelectedInstruction, SelectedInstructionProvenance, SelectedOperand, SelectedSuccessor,
    SelectedSuccessorRole, VirtualRegister, VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, StructuralTypeId,
};
use std::sync::Arc;
use target::NativeTarget;
use target_vocabulary::{
    LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
    TerminalPsiProvenance,
};
use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};

#[test]
fn licm_hoists_narrow_scalar_loads_with_width_cse_and_refuses_mutable_store() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let load64_key = keys.load64.unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let load32_key = keys.load32.unwrap();
    let load32_row = env.constraint(load32_key).unwrap();
    let load16_key = keys.load16.unwrap();
    let load16_row = env.constraint(load16_key).unwrap();
    let load8_key = keys.load8.unwrap();
    let load8_row = env.constraint(load8_key).unwrap();
    let store_key = keys.store.unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let cmp_zero_key = keys.compare_i64_zero;
    let cmp_zero_row = env.constraint(cmp_zero_key).unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let br_row = env.constraint(br_key).unwrap();
    let ret_key = keys.return_unit;
    let vec_class = env
        .constraint(keys.packed_add_i16x8_reg.unwrap())
        .unwrap()
        .operands[2]
        .class;
    let gpr_class = load64_row.operands[0].class;
    let i64_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

    let op_from = |row: &RegisterInstructionConstraint, idx: usize, vreg: VirtualRegisterId| {
        SelectedOperand {
            operand: row.operands[idx].operand,
            virtual_register: vreg,
            access: row.operands[idx].access,
            class: row.operands[idx].class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    };

    let place_ro = PlaceId::new(1).unwrap();
    let place_rw = PlaceId::new(2).unwrap();
    let ty_id = StructuralTypeId::new(1).unwrap();
    let ro_ptr = VirtualRegisterId(0);
    let rw_ptr = VirtualRegisterId(1);
    let v_l64 = VirtualRegisterId(2);
    let v_l32_off0 = VirtualRegisterId(3);
    let v_l32_off8_a = VirtualRegisterId(4);
    let v_l32_off8_b = VirtualRegisterId(5);
    let v_l16 = VirtualRegisterId(6);
    let v_l8 = VirtualRegisterId(7);
    let v_rw = VirtualRegisterId(8);

    let mk_param = |place: PlaceId, position: u32, access: StructuralAccess| {
        let shape = ValueShape {
            class: ValueClass::Integer,
            byte_size: 8,
            alignment: 8,
        };
        LegalizedCallUnitParameter {
            semantic: StructuralParameterDeclaration {
                place,
                position,
                structural_type: ty_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                qualifications: vec![],
                projected_qualifications: Vec::new(),
                additional_input_qualifications: vec![],
            },
            target: TargetStructuralParameter {
                place,
                structural_type: ty_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                projected_qualifications: std::sync::Arc::from([]),
                shape,
                placement: ValuePlacement {
                    shape,
                    locations: vec![],
                },
            },
        }
    };

    let body = vec![
        // Load64 at offset 0 and Load32 at offset 0: distinct widths must NOT CSE together.
        SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: (vec![
                op_from(load64_row, 0, ro_ptr),
                op_from(load64_row, 1, v_l64),
            ])
            .into(),
            implicit_uses: (load64_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load64_row.implicit_defs.as_slice()).into(),
            clobbers: (load64_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(11),
            kind: SelectedInstructionKind::Load32 { byte_offset: 0 },
            constraint: load32_key,
            operands: (vec![
                op_from(load32_row, 0, ro_ptr),
                op_from(load32_row, 1, v_l32_off0),
            ])
            .into(),
            implicit_uses: (load32_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load32_row.implicit_defs.as_slice()).into(),
            clobbers: (load32_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        // Duplicate Load32 at offset 8: second must CSE to first.
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::Load32 { byte_offset: 8 },
            constraint: load32_key,
            operands: (vec![
                op_from(load32_row, 0, ro_ptr),
                op_from(load32_row, 1, v_l32_off8_a),
            ])
            .into(),
            implicit_uses: (load32_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load32_row.implicit_defs.as_slice()).into(),
            clobbers: (load32_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(13),
            kind: SelectedInstructionKind::Load32 { byte_offset: 8 },
            constraint: load32_key,
            operands: (vec![
                op_from(load32_row, 0, ro_ptr),
                op_from(load32_row, 1, v_l32_off8_b),
            ])
            .into(),
            implicit_uses: (load32_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load32_row.implicit_defs.as_slice()).into(),
            clobbers: (load32_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(14),
            kind: SelectedInstructionKind::Load16 { byte_offset: 12 },
            constraint: load16_key,
            operands: (vec![
                op_from(load16_row, 0, ro_ptr),
                op_from(load16_row, 1, v_l16),
            ])
            .into(),
            implicit_uses: (load16_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load16_row.implicit_defs.as_slice()).into(),
            clobbers: (load16_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(15),
            kind: SelectedInstructionKind::Load8 { byte_offset: 14 },
            constraint: load8_key,
            operands: (vec![op_from(load8_row, 0, ro_ptr), op_from(load8_row, 1, v_l8)]).into(),
            implicit_uses: (load8_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load8_row.implicit_defs.as_slice()).into(),
            clobbers: (load8_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        // Negative twin: Load32 from MutableBorrow parameter must NOT hoist.
        SelectedInstruction {
            id: SelectedInstructionId(16),
            kind: SelectedInstructionKind::Load32 { byte_offset: 0 },
            constraint: load32_key,
            operands: (vec![op_from(load32_row, 0, rw_ptr), op_from(load32_row, 1, v_rw)]).into(),
            implicit_uses: (load32_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load32_row.implicit_defs.as_slice()).into(),
            clobbers: (load32_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(17),
            kind: SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            constraint: store_key,
            operands: (vec![
                op_from(store_row, 0, rw_ptr),
                op_from(store_row, 1, v_l32_off8_b),
            ])
            .into(),
            implicit_uses: (store_row.implicit_uses.as_slice()).into(),
            implicit_defs: (store_row.implicit_defs.as_slice()).into(),
            clobbers: (store_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(18),
            kind: SelectedInstructionKind::CompareI64Zero,
            constraint: cmp_zero_key,
            operands: (vec![op_from(cmp_zero_row, 0, v_l32_off8_b)]).into(),
            implicit_uses: (cmp_zero_row.implicit_uses.as_slice()).into(),
            implicit_defs: (cmp_zero_row.implicit_defs.as_slice()).into(),
            clobbers: (cmp_zero_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let mk_scratch = |id: VirtualRegisterId, inst_id: u32| VirtualRegister {
        id,
        class: gpr_class,
        scalar_type: i64_ty(),
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(inst_id),
            operand: 1,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let vregs = vec![
        VirtualRegister {
            id: ro_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_ro,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: rw_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_rw,
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        mk_scratch(v_l64, 10),
        mk_scratch(v_l32_off0, 11),
        mk_scratch(v_l32_off8_a, 12),
        mk_scratch(v_l32_off8_b, 13),
        mk_scratch(v_l16, 14),
        mk_scratch(v_l8, 15),
        mk_scratch(v_rw, 16),
    ];

    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![],
                edges: vec![],
            },
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: vec![].into(),
                parameters: vec![
                    mk_param(place_ro, 0, StructuralAccess::SharedBorrow),
                    mk_param(place_rw, 1, StructuralAccess::MutableBorrow),
                ],
                structural_places: vec![],
                entry_claims: vec![],
                block_entry_claims: Vec::new(),
                published_service_ceiling: vec![],
            }),
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::Jump,
                        constraint: jump_key,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: SelectedSuccessor {
                        block: SelectedBlockId(1),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(2).unwrap(),
                        psi_edge: Some(EdgeId::new(1).unwrap()),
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
                instructions: body,
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(20),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: br_key,
                        operands: Default::default(),
                        implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                        clobbers: (br_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: SelectedSuccessor {
                        block: SelectedBlockId(1),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(2).unwrap(),
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                    when_zero: SelectedSuccessor {
                        block: SelectedBlockId(2),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(3).unwrap(),
                        psi_edge: Some(EdgeId::new(3).unwrap()),
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(30),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            },
        ]),
    };

    let changed = hoist_loop_invariants(&mut func, &env, vec_class, |_| 0, |_| false);
    assert!(changed, "narrow scalar loads from SharedBorrow must hoist");

    let preheader_loads: Vec<&SelectedInstructionKind> = func.blocks[0]
        .instructions
        .iter()
        .map(|i| &i.kind)
        .filter(|k| {
            matches!(
                k,
                SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Load16 { .. }
                    | SelectedInstructionKind::Load8 { .. }
            )
        })
        .collect();
    assert_eq!(
        preheader_loads.len(),
        5,
        "expected 5 unique SharedBorrow loads (Load64@0, Load32@0, Load32@8, Load16@12, Load8@14) hoisted with duplicate Load32@8 CSE-deleted, got {preheader_loads:?}"
    );
    let remaining_loop_loads: Vec<&SelectedInstructionKind> = func.blocks[1]
        .instructions
        .iter()
        .map(|i| &i.kind)
        .filter(|k| {
            matches!(
                k,
                SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Load16 { .. }
                    | SelectedInstructionKind::Load8 { .. }
            )
        })
        .collect();
    assert_eq!(
        remaining_loop_loads,
        vec![&SelectedInstructionKind::Load32 { byte_offset: 0 }],
        "only the MutableBorrow Load32 must remain in the loop body"
    );
    let cmp = func.blocks[1]
        .instructions
        .iter()
        .find(|i| matches!(i.kind, SelectedInstructionKind::CompareI64Zero))
        .unwrap();
    assert_eq!(
        cmp.operands[0].virtual_register, v_l32_off8_a,
        "CSE must rewrite uses of duplicate Load32@8 to the hoisted Load32@8 register"
    );
}

#[test]
fn licm_hoists_ephemeral_gpr_for_vec_load_and_cses_duplicate_loads() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let ao_key = keys.address_offset.unwrap();
    let ao_row = env.constraint(ao_key).unwrap();
    let pload_key = keys.packed_load_128.unwrap();
    let pload_row = env.constraint(pload_key).unwrap();
    let mat_key = keys.materialize_i64;
    let mat_row = env.constraint(mat_key).unwrap();
    let from_pair_key = keys.packed_from_gpr64_pair.unwrap();
    let from_pair_row = env.constraint(from_pair_key).unwrap();
    let add_vec_key = keys.packed_add_i16x8_reg.unwrap();
    let add_vec_row = env.constraint(add_vec_key).unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let br_row = env.constraint(br_key).unwrap();
    let ret_key = keys.return_unit;
    let vec_class = add_vec_row.operands[2].class;
    let gpr_class = ao_row.operands[0].class;
    let i64_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
    let u128_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

    let op_from = |row: &RegisterInstructionConstraint, idx: usize, vreg: VirtualRegisterId| {
        SelectedOperand {
            operand: row.operands[idx].operand,
            virtual_register: vreg,
            access: row.operands[idx].access,
            class: row.operands[idx].class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    };

    let place_ro = PlaceId::new(1).unwrap();
    let ty_id = StructuralTypeId::new(1).unwrap();
    let ro_ptr = VirtualRegisterId(0);
    let addr_a = VirtualRegisterId(1);
    let vec_a = VirtualRegisterId(2);
    let addr_dup = VirtualRegisterId(3);
    let vec_dup = VirtualRegisterId(4);
    let gpr_neg1 = VirtualRegisterId(5);
    let vec_alpha = VirtualRegisterId(6);
    let vec_sum = VirtualRegisterId(7);

    let shape = ValueShape {
        class: ValueClass::Integer,
        byte_size: 8,
        alignment: 8,
    };
    let param_ro = LegalizedCallUnitParameter {
        semantic: StructuralParameterDeclaration {
            place: place_ro,
            position: 0,
            structural_type: ty_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: vec![],
            projected_qualifications: Vec::new(),
            additional_input_qualifications: vec![],
        },
        target: TargetStructuralParameter {
            place: place_ro,
            structural_type: ty_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            projected_qualifications: std::sync::Arc::from([]),
            shape,
            placement: ValuePlacement {
                shape,
                locations: vec![],
            },
        },
    };

    let body = vec![
        SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::AddressOffset { byte_offset: 16 },
            constraint: ao_key,
            operands: (vec![op_from(ao_row, 0, ro_ptr), op_from(ao_row, 1, addr_a)]).into(),
            implicit_uses: (ao_row.implicit_uses.as_slice()).into(),
            implicit_defs: (ao_row.implicit_defs.as_slice()).into(),
            clobbers: (ao_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(11),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            constraint: pload_key,
            operands: (vec![op_from(pload_row, 0, addr_a), op_from(pload_row, 1, vec_a)]).into(),
            implicit_uses: (pload_row.implicit_uses.as_slice()).into(),
            implicit_defs: (pload_row.implicit_defs.as_slice()).into(),
            clobbers: (pload_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::AddressOffset { byte_offset: 16 },
            constraint: ao_key,
            operands: (vec![op_from(ao_row, 0, ro_ptr), op_from(ao_row, 1, addr_dup)]).into(),
            implicit_uses: (ao_row.implicit_uses.as_slice()).into(),
            implicit_defs: (ao_row.implicit_defs.as_slice()).into(),
            clobbers: (ao_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(13),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            constraint: pload_key,
            operands: (vec![
                op_from(pload_row, 0, addr_dup),
                op_from(pload_row, 1, vec_dup),
            ])
            .into(),
            implicit_uses: (pload_row.implicit_uses.as_slice()).into(),
            implicit_defs: (pload_row.implicit_defs.as_slice()).into(),
            clobbers: (pload_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(14),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Signed(-1),
            },
            constraint: mat_key,
            operands: (vec![op_from(mat_row, 0, gpr_neg1)]).into(),
            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(15),
            kind: SelectedInstructionKind::PackedFromGpr64Pair,
            constraint: from_pair_key,
            operands: (vec![
                op_from(from_pair_row, 0, gpr_neg1),
                op_from(from_pair_row, 1, gpr_neg1),
                op_from(from_pair_row, 2, vec_alpha),
            ])
            .into(),
            implicit_uses: (from_pair_row.implicit_uses.as_slice()).into(),
            implicit_defs: (from_pair_row.implicit_defs.as_slice()).into(),
            clobbers: (from_pair_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(16),
            kind: SelectedInstructionKind::PackedAddI16x8Reg,
            constraint: add_vec_key,
            operands: (vec![
                op_from(add_vec_row, 0, vec_dup),
                op_from(add_vec_row, 1, vec_alpha),
                op_from(add_vec_row, 2, vec_sum),
            ])
            .into(),
            implicit_uses: (add_vec_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_vec_row.implicit_defs.as_slice()).into(),
            clobbers: (add_vec_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let mk_vreg = |id: VirtualRegisterId,
                   class: RegisterClassId,
                   scalar_type: ScalarType,
                   inst_id: u32| VirtualRegister {
        id,
        class,
        scalar_type,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(inst_id),
            operand: 1,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let vregs = vec![
        VirtualRegister {
            id: ro_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_ro,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        mk_vreg(addr_a, gpr_class, i64_ty(), 10),
        mk_vreg(vec_a, vec_class, u128_ty(), 11),
        mk_vreg(addr_dup, gpr_class, i64_ty(), 12),
        mk_vreg(vec_dup, vec_class, u128_ty(), 13),
        mk_vreg(gpr_neg1, gpr_class, i64_ty(), 14),
        mk_vreg(vec_alpha, vec_class, u128_ty(), 15),
        mk_vreg(vec_sum, vec_class, u128_ty(), 16),
    ];

    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![],
                edges: vec![],
            },
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: vec![].into(),
                parameters: vec![param_ro],
                structural_places: vec![],
                entry_claims: vec![],
                block_entry_claims: Vec::new(),
                published_service_ceiling: vec![],
            }),
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::Jump,
                        constraint: jump_key,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: SelectedSuccessor {
                        block: SelectedBlockId(1),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(2).unwrap(),
                        psi_edge: Some(EdgeId::new(1).unwrap()),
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
                instructions: body,
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(20),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: br_key,
                        operands: Default::default(),
                        implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                        clobbers: (br_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: SelectedSuccessor {
                        block: SelectedBlockId(1),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(2).unwrap(),
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                    when_zero: SelectedSuccessor {
                        block: SelectedBlockId(2),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(3).unwrap(),
                        psi_edge: Some(EdgeId::new(3).unwrap()),
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(30),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            },
        ]),
    };

    let changed = hoist_loop_invariants(&mut func, &env, vec_class, |_| 0, |_| false);
    assert!(changed);
    let preheader_vec_loads = func.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::PackedLoad128 { .. }))
        .count();
    assert_eq!(
        preheader_vec_loads, 1,
        "expected exactly 1 hoisted PackedLoad128 with duplicate CSE'd"
    );
    assert!(
        func.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::PackedFromGpr64Pair)),
        "expected ephemeral MaterializeI64 + PackedFromGpr64Pair to hoist"
    );
    let add = func.blocks[1]
        .instructions
        .iter()
        .find(|i| matches!(i.kind, SelectedInstructionKind::PackedAddI16x8Reg))
        .unwrap();
    assert_eq!(
        add.operands[0].virtual_register, vec_a,
        "duplicate PackedLoad128 must CSE to the hoisted vec_a register"
    );
}

#[test]
fn compute_dominators_if_cyclic_skips_dag_and_computes_euler_for_loops() {
    // Pure diamond DAG: 0 -> {1, 2}, 1 -> 3, 2 -> 3.
    let dag_succs = FlatBlockGraph {
        offsets: &[0, 2, 3, 4, 4],
        targets: &[1, 2, 3, 3],
    };
    let dag_preds = FlatBlockGraph {
        offsets: &[0, 0, 1, 2, 4],
        targets: &[0, 0, 1, 2],
    };
    assert!(compute_dominators_if_cyclic(4, 0, &dag_preds, &dag_succs).is_none());

    // Cyclic CFG: 0 -> 1, 1 -> {2, 3}, 2 -> 1; unreachable block 4 -> 1.
    let loop_succs = FlatBlockGraph {
        offsets: &[0, 1, 3, 4, 4, 5],
        targets: &[1, 2, 3, 1, 1],
    };
    let loop_preds = FlatBlockGraph {
        offsets: &[0, 0, 3, 4, 5, 5],
        targets: &[0, 2, 4, 1, 1],
    };
    let doms = compute_dominators_if_cyclic(5, 0, &loop_preds, &loop_succs)
        .expect("cyclic CFG must compute dominators");
    assert!(doms.dominates(0, 1));
    assert!(doms.dominates(1, 2));
    assert!(doms.dominates(1, 3));
    assert!(!doms.dominates(2, 3));
    assert!(!doms.dominates(1, 4));
    assert!(!doms.dominates(4, 4));
}

#[test]
fn loop_pressure_liveness_worklist_handles_backedge_params_and_exit_live() {
    // Loop blocks [1, 2, 3] plus exit block [4] inside a 5-block function (0=preheader).
    // Edges: 0 -> 1, 1 -> {2, 4}, 2 -> {3, 1}, 3 -> 1.
    let succs = FlatBlockGraph {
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
            succs: &succs,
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
    // Bit 0 is defined only in block 1 and used only in exit 3; bit 1 is defined only in
    // block 2 and used only in exit 4. Exact liveness must NOT leak bit 1 into block 1
    // or bit 0 into block 2.
    let succs = FlatBlockGraph {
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
            succs: &succs,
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
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedCallTarget, SelectedFunctionContracts,
        SelectedLocalStorageSlot, SelectedStructuralBinding, SelectedStructuralTransport,
        SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, PlaceId};

    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let gpr_class = env
        .physical()
        .model()
        .classes
        .first()
        .map(|c| c.id)
        .unwrap();
    let key = env.selected_keys().jump;
    let mk_op = |idx: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
        operand: idx,
        virtual_register: VirtualRegisterId(reg),
        access,
        class: gpr_class,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    };
    let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };

    let slot_a = LocalStorageSlotId::Boundary {
        operation: OperationId::new(1).unwrap(),
    };
    let slot_b = LocalStorageSlotId::Boundary {
        operation: OperationId::new(2).unwrap(),
    };
    let b0 = SelectedBlockId(0);
    let sb0 = BlockId::new(1).unwrap();

    let make_fn =
        |insts: Vec<SelectedInstruction>, terminator: SelectedTerminator| SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![
                    SelectedLocalStorageSlot {
                        id: slot_a,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(slot_a),
                    },
                    SelectedLocalStorageSlot {
                        id: slot_b,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(slot_b),
                    },
                ],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                structural_block_parameters: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: b0,
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: b0,
                origin: SelectedBlockOrigin::Source(sb0),
                instructions: insts,
                terminator,
            }]),
        };

    // 1. Positive / negative twin for `build_pointer_origins` multi-def `FrameAddress`:
    //    `slot_a` uses single-def vreg 10 (tracked, non-escaping);
    //    `slot_b` uses multi-def vreg 11 (untracked -> must be marked escaped).
    let fn_origins = make_fn(
        vec![
            mk_inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_a),
                    byte_offset: 0,
                },
                vec![mk_op(0, 10, RegisterOperandAccess::Def)],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    mk_op(0, 10, RegisterOperandAccess::Use),
                    mk_op(1, 12, RegisterOperandAccess::Def),
                ],
            ),
            mk_inst(
                3,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_b),
                    byte_offset: 0,
                },
                vec![mk_op(0, 11, RegisterOperandAccess::Def)],
            ),
        ],
        SelectedTerminator::Return {
            instruction: mk_inst(9, SelectedInstructionKind::ReturnUnit, Vec::new()),
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    );
    let ptr_info = build_pointer_origins(&fn_origins, |v| v == VirtualRegisterId(11));
    assert_eq!(
        ptr_info.origins.get(&VirtualRegisterId(10)),
        Some(&(LicmPtrRoot::Local(slot_a), 0))
    );
    assert!(!ptr_info.escaped_locals.contains(&slot_a));
    assert!(ptr_info.origins.get(&VirtualRegisterId(11)).is_none());
    assert!(
        ptr_info.escaped_locals.contains(&slot_b),
        "multi-def FrameAddress must mark its local slot escaped"
    );

    // 2. Positive / negative twins for `analyze_loop_writes`:
    let plain_succ = SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: None,
        block: b0,
        source_target: sb0,
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };
    let fn_clean = make_fn(
        Vec::new(),
        SelectedTerminator::Jump {
            instruction: mk_inst(10, SelectedInstructionKind::Jump, Vec::new()),
            successor: plain_succ.clone(),
        },
    );
    let empty_origins = VregStampMap::new();
    let clean_summary = analyze_loop_writes(&fn_clean, &[0], &empty_origins);
    assert!(!clean_summary.has_any_write);
    assert!(!clean_summary.has_unknown_write);
    assert!(!clean_summary.written_locals.contains(&slot_a));

    // Negative twin A: loop edge writes `slot_a` via `structural_bindings`.
    let mut writing_succ = plain_succ;
    writing_succ
        .structural_bindings
        .push(SelectedStructuralBinding {
            semantic: operation_operands::values::AbstractStructuralBinding {
                parameter: PlaceId::new(1).unwrap(),
                argument: terminal_psi::StructuralArgument::whole(
                    PlaceId::new(2).unwrap(),
                    StructuralAccess::Owned,
                ),
            },
            transport: SelectedStructuralTransport::WholeValue {
                argument: VirtualRegisterId(1),
                source_byte_offset: 0,
                destination: slot_a,
                byte_size: 8,
                alignment: 8,
            },
            source_indices: Vec::new(),
        });
    let fn_edge_write = make_fn(
        Vec::new(),
        SelectedTerminator::Jump {
            instruction: mk_inst(11, SelectedInstructionKind::Jump, Vec::new()),
            successor: writing_succ,
        },
    );
    let edge_summary = analyze_loop_writes(&fn_edge_write, &[0], &empty_origins);
    assert!(edge_summary.has_any_write);
    assert!(
        edge_summary.written_locals.contains(&slot_a),
        "structural_bindings destination local slot must be recorded as written"
    );

    // Negative twin B: loop block terminates in a call terminator (`TailCall`).
    let fn_invoke = make_fn(
        Vec::new(),
        SelectedTerminator::TailCall {
            instruction: mk_inst(
                12,
                SelectedInstructionKind::TailCall {
                    target: SelectedCallTarget::Machine(MachineId::new(2).unwrap()),
                },
                Vec::new(),
            ),
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    );
    let invoke_summary = analyze_loop_writes(&fn_invoke, &[0], &empty_origins);
    assert!(invoke_summary.has_any_write);
    assert!(
        invoke_summary.has_unknown_write,
        "call terminator inside loop must mark has_unknown_write"
    );

    // Scratch reuse: rostered local write on loop 0 must not leak into clean loop 1.
    let mut fn_two_loops = make_fn(
        vec![mk_inst(
            40,
            SelectedInstructionKind::CopyI64,
            vec![
                mk_op(0, 1, RegisterOperandAccess::Use),
                mk_op(1, 2, RegisterOperandAccess::Def),
            ],
        )],
        SelectedTerminator::Jump {
            instruction: mk_inst(41, SelectedInstructionKind::Jump, Vec::new()),
            successor: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: b0,
                source_target: sb0,
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    );
    let mut second_block = fn_two_loops.blocks[0].clone();
    second_block.id = SelectedBlockId(1);
    second_block.instructions = vec![mk_inst(
        42,
        SelectedInstructionKind::CopyI64,
        vec![
            mk_op(0, 1, RegisterOperandAccess::Use),
            mk_op(1, 3, RegisterOperandAccess::Def),
        ],
    )];
    fn_two_loops.blocks = SelectedBlocks::from(vec![fn_two_loops.blocks[0].clone(), second_block]);
    fn_two_loops
        .memory_accesses
        .push(selected_instructions::SelectedMemoryAccess {
            instruction: SelectedInstructionId(40),
            origin: SelectedMemoryAccessOrigin::Block(sb0),
            place: PlaceId::new(10).unwrap(),
            role: SelectedMemoryAccessRole::WriteLocal { slot: slot_a },
            byte_offset: 0,
            byte_count: 8,
        });
    let mut scratch = LoopWriteScratch::new();
    let s0 =
        analyze_loop_writes_with_scratch(&fn_two_loops, &[0], &empty_origins, &mut scratch, false);
    assert!(s0.has_any_write && s0.written_locals.contains(&slot_a));
    let s1 =
        analyze_loop_writes_with_scratch(&fn_two_loops, &[1], &empty_origins, &mut scratch, false);
    assert!(
        !s1.has_any_write && !s1.written_locals.contains(&slot_a) && s1.written_places.is_empty()
    );
}

#[test]
fn hoist_loop_invariants_prunes_cse_memory_accesses_and_guards_settlements_and_spills() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let load_key = keys.load64.expect("x86_64 load64");
    let load_row = env.constraint(load_key).unwrap();
    let add_key = keys.add_i64;
    let add_row = env.constraint(add_key).unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let br_row = env.constraint(br_key).unwrap();
    let ret_key = keys.return_unit;
    let gpr_class = load_row.operands[0].class;
    let vec_class = env
        .constraint(keys.packed_load_128.expect("packed_load_128"))
        .unwrap()
        .operands[1]
        .class;
    let place_ro = PlaceId::new(1).unwrap();
    let ty_id = StructuralTypeId::new(1).unwrap();
    let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).expect("i64 type"));
    let shape = ValueShape {
        class: ValueClass::Integer,
        byte_size: 8,
        alignment: 8,
    };
    let param_ro = LegalizedCallUnitParameter {
        semantic: StructuralParameterDeclaration {
            place: place_ro,
            position: 0,
            structural_type: ty_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: vec![],
            projected_qualifications: Vec::new(),
            additional_input_qualifications: vec![],
        },
        target: TargetStructuralParameter {
            place: place_ro,
            structural_type: ty_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            projected_qualifications: std::sync::Arc::from([]),
            shape,
            placement: ValuePlacement {
                shape,
                locations: vec![],
            },
        },
    };
    let ro_ptr = VirtualRegisterId(1);
    let ld_a = VirtualRegisterId(2);
    let ld_dup = VirtualRegisterId(3);
    let sum = VirtualRegisterId(4);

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

    let make_func = |settled_block: Option<SelectedBlockId>, spill_dup: bool| {
        let body = vec![
            SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load_key,
                operands: make_operands(load_row, &[ro_ptr, ld_a]).into(),
                implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load_row.implicit_defs.as_slice()).into(),
                clobbers: (load_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load_key,
                operands: make_operands(load_row, &[ro_ptr, ld_dup]).into(),
                implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load_row.implicit_defs.as_slice()).into(),
                clobbers: (load_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(12),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: add_key,
                operands: make_operands(add_row, &[ld_a, ld_dup, sum]).into(),
                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                clobbers: (add_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        let mk_vreg = |id: VirtualRegisterId, inst_id: u32| VirtualRegister {
            id,
            class: gpr_class,
            scalar_type: i64_ty,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(inst_id),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: vec![],
                    edges: vec![],
                },
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: vec![].into(),
                    parameters: vec![param_ro.clone()],
                    structural_places: vec![],
                    entry_claims: vec![],
                    block_entry_claims: Vec::new(),
                    published_service_ceiling: vec![],
                }),
                local_storage_slots: if spill_dup {
                    vec![selected_instructions::SelectedLocalStorageSlot {
                        id: LocalStorageSlotId::Spill { register: ld_dup },
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(
                            LocalStorageSlotId::Spill { register: ld_dup },
                        ),
                    }]
                } else {
                    vec![]
                },
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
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
                    .map(|b| make_settlement(b, 0))
                    .collect(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: ro_ptr,
                        class: gpr_class,
                        scalar_type: i64_ty,
                        origin: VirtualRegisterOrigin::StructuralParameter {
                            place: place_ro,
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    mk_vreg(ld_a, 10),
                    mk_vreg(ld_dup, 11),
                    mk_vreg(sum, 12),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::Jump,
                            constraint: jump_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(1).unwrap()),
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
                    instructions: body,
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(20),
                            kind: SelectedInstructionKind::ConditionalBranchNonZero,
                            constraint: br_key,
                            operands: Default::default(),
                            implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                            clobbers: (br_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        when_nonzero: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            structural_case: None,
                            bindings: vec![],
                            structural_bindings: vec![],
                            work: vec![],
                        },
                        when_zero: SelectedSuccessor {
                            block: SelectedBlockId(2),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(3).unwrap(),
                            psi_edge: Some(EdgeId::new(3).unwrap()),
                            structural_case: None,
                            bindings: vec![],
                            structural_bindings: vec![],
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(30),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(4).unwrap(),
                    },
                },
            ]),
        }
    };

    // Positive twin: first Load64 hoists and updates origin; duplicate Load64 is CSE-deleted
    // and its dangling SelectedMemoryAccess record is pruned.
    let mut plain = make_func(None, false);
    assert!(hoist_loop_invariants(
        &mut plain,
        &env,
        vec_class,
        |_| 0,
        |_| false
    ));
    assert_eq!(plain.memory_accesses.len(), 1);
    assert_eq!(
        plain.memory_accesses[0].instruction,
        SelectedInstructionId(10)
    );
    assert_eq!(
        plain.memory_accesses[0].origin,
        SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap())
    );

    // Negative twin A: settled preheader must not receive hoisted instructions.
    let mut settled_pre = make_func(Some(SelectedBlockId(0)), false);
    assert!(!hoist_loop_invariants(
        &mut settled_pre,
        &env,
        vec_class,
        |_| 0,
        |_| false
    ));
    assert!(settled_pre.blocks[0].instructions.is_empty());

    // Negative twin B: settled loop block must not lose hoisted instructions.
    let mut settled_loop = make_func(Some(SelectedBlockId(1)), false);
    assert!(!hoist_loop_invariants(
        &mut settled_loop,
        &env,
        vec_class,
        |_| 0,
        |_| false
    ));
    assert_eq!(settled_loop.blocks[1].instructions.len(), 3);

    // Negative twin C: spill-referenced duplicate load destination must not be CSE-deleted.
    let mut spilled = make_func(None, true);
    assert!(hoist_loop_invariants(
        &mut spilled,
        &env,
        vec_class,
        |_| 0,
        |_| false
    ));
    assert!(
        spilled
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .any(|inst| inst.id == SelectedInstructionId(11)),
        "spill-referenced Load64(11) must remain defined rather than being CSE-deleted"
    );
    assert_eq!(spilled.memory_accesses.len(), 2);
}

#[test]
fn licm_guards_provenance_transfer_across_obligation_and_crash_barriers() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let mat_key = keys.materialize_i64;
    let mat_row = env.constraint(mat_key).unwrap();
    let cmp_zero_key = keys.compare_i64_zero;
    let cmp_zero_row = env.constraint(cmp_zero_key).unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let br_row = env.constraint(br_key).unwrap();
    let ret_key = keys.return_unit;
    let vec_class = env
        .constraint(keys.packed_add_i16x8_reg.unwrap())
        .unwrap()
        .operands[2]
        .class;
    let gpr_class = mat_row.operands[0].class;
    let i64_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

    let op_from = |row: &RegisterInstructionConstraint, idx: usize, vreg: VirtualRegisterId| {
        SelectedOperand {
            operand: row.operands[idx].operand,
            virtual_register: vreg,
            access: row.operands[idx].access,
            class: row.operands[idx].class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    };

    let make_func = |with_later_obligation_barrier: bool, unclaimed_work: bool| {
        let op_id = OperationId::new(7).unwrap();
        let mut mat_prov = SelectedInstructionProvenance::default();
        if !unclaimed_work {
            mat_prov.operations.push(op_id);
        }
        mat_prov
            .work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                units: 1,
            });
        let mut cmp_prov = SelectedInstructionProvenance::default();
        if with_later_obligation_barrier {
            cmp_prov
                .obligations
                .push(semantic_vocabulary::ObligationId::new(1).unwrap());
        }

        let v_const = VirtualRegisterId(0);
        let body = vec![
            SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(42),
                },
                constraint: mat_key,
                operands: (vec![op_from(mat_row, 0, v_const)]).into(),
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: mat_prov,
            },
            SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: cmp_zero_key,
                operands: (vec![op_from(cmp_zero_row, 0, v_const)]).into(),
                implicit_uses: (cmp_zero_row.implicit_uses.as_slice()).into(),
                implicit_defs: (cmp_zero_row.implicit_defs.as_slice()).into(),
                clobbers: (cmp_zero_row.clobbers.as_slice()).into(),
                provenance: cmp_prov,
            },
        ];
        let vregs = vec![VirtualRegister {
            id: v_const,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(10),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        }];

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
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
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::Jump,
                            constraint: jump_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(1).unwrap()),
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
                    instructions: body,
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::ConditionalBranchNonZero,
                            constraint: br_key,
                            operands: Default::default(),
                            implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        when_nonzero: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            structural_case: None,
                            bindings: vec![],
                            structural_bindings: vec![],
                            work: vec![],
                        },
                        when_zero: SelectedSuccessor {
                            block: SelectedBlockId(2),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(3).unwrap(),
                            psi_edge: Some(EdgeId::new(3).unwrap()),
                            structural_case: None,
                            bindings: vec![],
                            structural_bindings: vec![],
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(4).unwrap(),
                    },
                },
            ]),
        }
    };

    // Positive twin: clean work-bearing MaterializeI64 hoists and transfers work to terminator.
    let mut clean = make_func(false, false);
    assert!(hoist_loop_invariants(
        &mut clean,
        &env,
        vec_class,
        |_| 0,
        |_| false
    ));
    assert_eq!(clean.blocks[0].instructions.len(), 1);
    let term_prov = &terminator_instruction(&clean.blocks[1].terminator).provenance;
    assert!(term_prov.work_settles_only_claimed_sites());
    assert_eq!(term_prov.work.len(), 1);

    // Negative twin 1: later obligation-bearing instruction blocks transferring work past it.
    let mut barred = make_func(true, false);
    assert!(!hoist_loop_invariants(
        &mut barred,
        &env,
        vec_class,
        |_| 0,
        |_| false
    ));
    assert!(barred.blocks[0].instructions.is_empty());

    // Negative twin 2: unclaimed work settlement on instruction blocks hoisting.
    let mut unclaimed = make_func(false, true);
    assert!(!hoist_loop_invariants(
        &mut unclaimed,
        &env,
        vec_class,
        |_| 0,
        |_| false
    ));
    assert!(unclaimed.blocks[0].instructions.is_empty());

    // Negative twin 3: later instruction carrying `inlined_obligations` blocks transferring
    // hoisted work to the terminator.
    let mut inlined_barred = make_func(false, false);
    inlined_barred.blocks[1].instructions[1]
        .provenance
        .push_inlined_obligation(
            MachineId::new(9).unwrap(),
            semantic_vocabulary::ObligationId::new(2).unwrap(),
        );
    assert!(!hoist_loop_invariants(
        &mut inlined_barred,
        &env,
        vec_class,
        |_| 0,
        |_| false
    ));
    assert!(inlined_barred.blocks[0].instructions.is_empty());

    // Negative twin 4: later trapping instruction (`ExactRemainderI64`) blocks transferring
    // hoisted work to the terminator.
    let mut trap_barred = make_func(false, false);
    let add_row = env.constraint(keys.add_i64).unwrap();
    trap_barred.blocks[1].instructions.insert(
        1,
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::ExactRemainderI64 {
                obligation: semantic_vocabulary::ObligationId::new(3).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [1; 32],
                ),
            },
            constraint: keys.add_i64,
            operands: (vec![
                op_from(add_row, 0, VirtualRegisterId(0)),
                op_from(add_row, 1, VirtualRegisterId(0)),
                op_from(add_row, 2, VirtualRegisterId(0)),
            ])
            .into(),
            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
            clobbers: (add_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    );
    assert!(!hoist_loop_invariants(
        &mut trap_barred,
        &env,
        vec_class,
        |_| 0,
        |_| false
    ));
    assert!(trap_barred.blocks[0].instructions.is_empty());
}

#[test]
fn loop_scalar_promotion_guards_structural_exit_bindings_obligations_and_invariant_params() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let load64_key = keys.load64.unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_key = keys.store.unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let add_imm_key = keys.add_i64_immediate;
    let add_imm_row = env.constraint(add_imm_key).unwrap();
    let cmp_zero_key = keys.compare_i64_zero;
    let cmp_zero_row = env.constraint(cmp_zero_key).unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let br_row = env.constraint(br_key).unwrap();
    let ret_key = keys.return_unit;
    let vec_class = env
        .constraint(keys.packed_load_128.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let gpr_class = load64_row.operands[0].class;
    let u64_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let op_from = |row: &RegisterInstructionConstraint, idx: usize, vreg: VirtualRegisterId| {
        SelectedOperand {
            operand: row.operands[idx].operand,
            virtual_register: vreg,
            access: row.operands[idx].access,
            class: row.operands[idx].class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    };

    let place_mut = PlaceId::new(1).unwrap();
    let place_exit_param = PlaceId::new(2).unwrap();
    let ty_struct = StructuralTypeId::new(1).unwrap();
    let dst_slot = LocalStorageSlotId::Structural {
        place: place_exit_param,
        operation: OperationId::new(1).unwrap(),
    };
    let shape = ValueShape {
        class: ValueClass::Integer,
        byte_size: 8,
        alignment: 8,
    };
    let param_mut = LegalizedCallUnitParameter {
        semantic: StructuralParameterDeclaration {
            place: place_mut,
            position: 0,
            structural_type: ty_struct,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::MutableBorrow,
            qualifications: vec![],
            projected_qualifications: Vec::new(),
            additional_input_qualifications: vec![],
        },
        target: TargetStructuralParameter {
            place: place_mut,
            structural_type: ty_struct,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::MutableBorrow,
            projected_qualifications: std::sync::Arc::from([]),
            shape,
            placement: ValuePlacement {
                shape,
                locations: vec![],
            },
        },
    };

    let build_func = |with_exit_structural_binding: bool,
                      with_store_obligation: bool,
                      via_header_param: bool| {
        let root_ptr = VirtualRegisterId(0);
        let header_ptr = VirtualRegisterId(1);
        let active_ptr = if via_header_param {
            header_ptr
        } else {
            root_ptr
        };
        let loaded = VirtualRegisterId(2);
        let incremented = VirtualRegisterId(3);
        let mut store_prov = SelectedInstructionProvenance::default();
        if with_store_obligation {
            store_prov
                .obligations
                .push(semantic_vocabulary::ObligationId::new(1).unwrap());
        }

        let pre_bindings = if via_header_param {
            vec![selected_instructions::SelectedValueBinding {
                semantic: operation_operands::values::ValueBinding {
                    argument: semantic_vocabulary::ValueId::new(1).unwrap(),
                    parameter: semantic_vocabulary::ValueId::new(2).unwrap(),
                    scalar_type: u64_ty(),
                },
                transport: selected_instructions::SelectedValueTransport::Registers {
                    argument: root_ptr,
                    parameter: header_ptr,
                },
            }]
        } else {
            vec![]
        };
        let back_bindings = if via_header_param {
            vec![selected_instructions::SelectedValueBinding {
                semantic: operation_operands::values::ValueBinding {
                    argument: semantic_vocabulary::ValueId::new(2).unwrap(),
                    parameter: semantic_vocabulary::ValueId::new(2).unwrap(),
                    scalar_type: u64_ty(),
                },
                transport: selected_instructions::SelectedValueTransport::Registers {
                    argument: header_ptr,
                    parameter: header_ptr,
                },
            }]
        } else {
            vec![]
        };
        let exit_structural_bindings = if with_exit_structural_binding {
            vec![selected_instructions::SelectedStructuralBinding {
                semantic: operation_operands::values::AbstractStructuralBinding {
                    parameter: place_exit_param,
                    argument: terminal_psi::StructuralArgument::whole(
                        place_mut,
                        StructuralAccess::MutableBorrow,
                    ),
                },
                transport: selected_instructions::SelectedStructuralTransport::WholeValue {
                    argument: active_ptr,
                    source_byte_offset: 0,
                    destination: dst_slot,
                    byte_size: 8,
                    alignment: 8,
                },
                source_indices: vec![],
            }]
        } else {
            vec![]
        };

        let mut vregs = vec![
            VirtualRegister {
                id: root_ptr,
                class: gpr_class,
                scalar_type: u64_ty(),
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: place_mut,
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: loaded,
                class: gpr_class,
                scalar_type: u64_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(10),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: incremented,
                class: gpr_class,
                scalar_type: u64_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(11),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        if via_header_param {
            vregs.push(VirtualRegister {
                id: header_ptr,
                class: gpr_class,
                scalar_type: u64_ty(),
                origin: VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(1),
                    parameter_index: 0,
                    source_value: semantic_vocabulary::ValueId::new(2).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: vec![].into(),
                    parameters: vec![param_mut.clone()],
                    structural_places: vec![],
                    entry_claims: vec![],
                    block_entry_claims: Vec::new(),
                    published_service_ceiling: vec![],
                }),
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: dst_slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(dst_slot),
                }],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::Jump,
                            constraint: jump_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            structural_case: None,
                            bindings: pre_bindings,
                            structural_bindings: vec![],
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![
                        SelectedInstruction {
                            id: SelectedInstructionId(10),
                            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                            constraint: load64_key,
                            operands: (vec![
                                op_from(load64_row, 0, active_ptr),
                                op_from(load64_row, 1, loaded),
                            ])
                            .into(),
                            implicit_uses: (load64_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (load64_row.implicit_defs.as_slice()).into(),
                            clobbers: (load64_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(11),
                            kind: SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
                            constraint: add_imm_key,
                            operands: (vec![
                                op_from(add_imm_row, 0, loaded),
                                op_from(add_imm_row, 1, incremented),
                            ])
                            .into(),
                            implicit_uses: (add_imm_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (add_imm_row.implicit_defs.as_slice()).into(),
                            clobbers: (add_imm_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(12),
                            kind: SelectedInstructionKind::Store {
                                byte_offset: 0,
                                byte_size: 8,
                            },
                            constraint: store_key,
                            operands: (vec![
                                op_from(store_row, 0, active_ptr),
                                op_from(store_row, 1, incremented),
                            ])
                            .into(),
                            implicit_uses: (store_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (store_row.implicit_defs.as_slice()).into(),
                            clobbers: (store_row.clobbers.as_slice()).into(),
                            provenance: store_prov,
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(13),
                            kind: SelectedInstructionKind::CompareI64Zero,
                            constraint: cmp_zero_key,
                            operands: (vec![op_from(cmp_zero_row, 0, incremented)]).into(),
                            implicit_uses: (cmp_zero_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (cmp_zero_row.implicit_defs.as_slice()).into(),
                            clobbers: (cmp_zero_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                    ],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::ConditionalBranchNonZero,
                            constraint: br_key,
                            operands: Default::default(),
                            implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        when_nonzero: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            structural_case: None,
                            bindings: back_bindings,
                            structural_bindings: vec![],
                            work: vec![],
                        },
                        when_zero: SelectedSuccessor {
                            block: SelectedBlockId(2),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(3).unwrap(),
                            psi_edge: Some(EdgeId::new(3).unwrap()),
                            structural_case: None,
                            bindings: vec![],
                            structural_bindings: exit_structural_bindings,
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(4).unwrap(),
                    },
                },
            ]),
        }
    };

    // Case 1: exit edge with structural binding MUST split into an EdgeTransfer block so
    // writeback stores execute BEFORE the structural binding rather than prepending to exit.
    let mut with_sb = build_func(true, false, false);
    assert!(hoist_loop_invariants(
        &mut with_sb,
        &env,
        vec_class,
        |_| 8,
        |_| false,
    ));
    assert_eq!(
        with_sb.blocks.len(),
        4,
        "structural-binding exit edge must split into a writeback EdgeTransfer block"
    );
    assert!(
        with_sb.blocks[2].instructions.is_empty(),
        "writeback store must not be prepended after the exit edge's structural binding"
    );
    assert!(
        with_sb.blocks[3]
            .instructions
            .iter()
            .any(|inst| matches!(inst.kind, SelectedInstructionKind::Store { .. })),
        "split EdgeTransfer block must hold the writeback Store before forwarding structural_bindings"
    );
    let wb_succ = &terminator_successors(&with_sb.blocks[3].terminator)[0];
    assert_eq!(wb_succ.structural_bindings.len(), 1);

    // Case 2: obligation-bearing Store must disqualify loop scalar promotion.
    let mut with_obl = build_func(false, true, false);
    assert!(!hoist_loop_invariants(
        &mut with_obl,
        &env,
        vec_class,
        |_| 8,
        |_| false,
    ));
    assert!(with_obl.blocks[0].instructions.is_empty());

    // Case 3: invariant header BlockParameter carrying `@mutable` struct pointer propagates
    // into `loop_ptr_origins` and promotes cleanly.
    let mut via_param = build_func(false, false, true);
    assert!(hoist_loop_invariants(
        &mut via_param,
        &env,
        vec_class,
        |_| 8,
        |_| false,
    ));
    assert!(
        via_param.blocks[0].instructions.iter().any(|inst| matches!(
            inst.kind,
            SelectedInstructionKind::Load64 { byte_offset: 0 }
        )),
        "invariant header parameter pointer must promote preheader Load64"
    );

    // Case 4: Store carrying `inlined_obligations` must disqualify loop scalar promotion.
    let mut with_inlined_obl = build_func(false, false, false);
    let store_inst = with_inlined_obl.blocks[1]
        .instructions
        .iter_mut()
        .find(|inst| matches!(inst.kind, SelectedInstructionKind::Store { .. }))
        .expect("loop body store");
    store_inst.provenance.push_inlined_obligation(
        MachineId::new(9).unwrap(),
        semantic_vocabulary::ObligationId::new(4).unwrap(),
    );
    assert!(
        !hoist_loop_invariants(&mut with_inlined_obl, &env, vec_class, |_| 8, |_| false),
        "Store carrying inlined_obligations must disqualify loop scalar promotion"
    );
    assert!(with_inlined_obl.blocks[0].instructions.is_empty());

    // Case 5: Store carrying an obligation-bearing write role (`WriteByteSpan`)
    // must disqualify loop scalar promotion.
    let mut with_obl_write = build_func(false, false, false);
    let store_id = with_obl_write.blocks[1]
        .instructions
        .iter()
        .find(|inst| matches!(inst.kind, SelectedInstructionKind::Store { .. }))
        .expect("loop body store")
        .id;
    Arc::make_mut(&mut with_obl_write.contracts)
        .memory_accesses
        .push(selected_instructions::SelectedMemoryAccess {
            instruction: store_id,
            origin: selected_instructions::SelectedMemoryAccessOrigin::Block(
                BlockId::new(2).unwrap(),
            ),
            place: PlaceId::new(1).unwrap(),
            byte_offset: 0,
            byte_count: 8,
            role: SelectedMemoryAccessRole::WriteByteSpan {
                length: ValueId::new(1).unwrap(),
                obligation: semantic_vocabulary::ObligationId::new(5).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [2; 32],
                ),
            },
        });
    assert!(
        !hoist_loop_invariants(&mut with_obl_write, &env, vec_class, |_| 8, |_| false),
        "Store with obligation write role must disqualify loop scalar promotion"
    );
    assert!(with_obl_write.blocks[0].instructions.is_empty());

    // Case 6: `CopyBytes` touching a tracked local and an untracked pointer must disqualify
    // the promoted `@mutable` structural parameter rather than ignoring the second endpoint.
    let mut with_copy_bytes = build_func(false, false, false);
    let copy_bytes_key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::CopyBytes)
        .unwrap();
    let copy_bytes_row = env.constraint(copy_bytes_key).unwrap();
    let local_slot = LocalStorageSlotId::Structural {
        place: PlaceId::new(99).unwrap(),
        operation: OperationId::new(99).unwrap(),
    };
    let v_local_ptr = VirtualRegisterId(50);
    let v_untracked_ptr = VirtualRegisterId(51);
    let v_len = VirtualRegisterId(52);
    let contracts_mut = Arc::make_mut(&mut with_copy_bytes.contracts);
    contracts_mut
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: local_slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
        });
    contracts_mut.virtual_registers.extend([
        VirtualRegister {
            id: v_local_ptr,
            class: gpr_class,
            scalar_type: u64_ty(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(80),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_untracked_ptr,
            class: gpr_class,
            scalar_type: u64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(99).unwrap(),
                parameter_index: 5,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_len,
            class: gpr_class,
            scalar_type: u64_ty(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(81),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ]);
    let fa_key = keys.frame_address.unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    with_copy_bytes.blocks[0]
        .instructions
        .push(SelectedInstruction {
            id: SelectedInstructionId(80),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: (vec![op_from(fa_row, 0, v_local_ptr)]).into(),
            implicit_uses: (fa_row.implicit_uses.as_slice()).into(),
            implicit_defs: (fa_row.implicit_defs.as_slice()).into(),
            clobbers: (fa_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        });
    with_copy_bytes.blocks[1]
        .instructions
        .push(SelectedInstruction {
            id: SelectedInstructionId(82),
            kind: SelectedInstructionKind::CopyBytes,
            constraint: copy_bytes_key,
            operands: (vec![
                op_from(copy_bytes_row, 0, v_untracked_ptr),
                op_from(copy_bytes_row, 1, v_local_ptr),
                op_from(copy_bytes_row, 2, v_len),
            ])
            .into(),
            implicit_uses: (copy_bytes_row.implicit_uses.as_slice()).into(),
            implicit_defs: (copy_bytes_row.implicit_defs.as_slice()).into(),
            clobbers: (copy_bytes_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        });
    assert!(
        !hoist_loop_invariants(&mut with_copy_bytes, &env, vec_class, |_| 8, |_| false),
        "CopyBytes with an untracked endpoint must disqualify structural parameter promotion"
    );

    // Case 6: critical exit edge targeting an existing `EdgeTransfer` block must NOT split
    // into an illegal `EdgeTransfer -> EdgeTransfer` chain.
    let mut with_edge_transfer_exit = build_func(true, false, false);
    let orig_exit_origin = SelectedBlockOrigin::EdgeTransfer {
        edge: EdgeId::new(3).unwrap(),
        target: BlockId::new(3).unwrap(),
    };
    with_edge_transfer_exit.blocks[2].origin = orig_exit_origin;
    assert!(
        !hoist_loop_invariants(
            &mut with_edge_transfer_exit,
            &env,
            vec_class,
            |_| 8,
            |_| false
        ),
        "critical exit edge targeting an EdgeTransfer block must refuse scalar promotion"
    );

    // Case 7: escaped `@mutable` structural parameter (derived via WrappingAddI64 with a
    // loop-variant offset and read through a sub-place memory_accesses row) must refuse
    // loop scalar promotion.
    let mut with_escaped_mut = build_func(false, false, false);
    let add_reg_key = keys.add_i64;
    let add_reg_row = env.constraint(add_reg_key).unwrap();
    let derived_ptr = VirtualRegisterId(61);
    let aliased_load = VirtualRegisterId(62);
    let contracts_mut = Arc::make_mut(&mut with_escaped_mut.contracts);
    contracts_mut.virtual_registers.extend([
        VirtualRegister {
            id: derived_ptr,
            class: gpr_class,
            scalar_type: u64_ty(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(60),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: aliased_load,
            class: gpr_class,
            scalar_type: u64_ty(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(61),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ]);
    contracts_mut
        .memory_accesses
        .push(selected_instructions::SelectedMemoryAccess {
            instruction: SelectedInstructionId(61),
            origin: selected_instructions::SelectedMemoryAccessOrigin::Block(
                BlockId::new(2).unwrap(),
            ),
            place: PlaceId::new(777).unwrap(),
            byte_offset: 0,
            byte_count: 8,
            role: selected_instructions::SelectedMemoryAccessRole::ReadPlace,
        });
    with_escaped_mut.blocks[1].instructions.insert(
        3,
        SelectedInstruction {
            id: SelectedInstructionId(60),
            kind: SelectedInstructionKind::WrappingAddI64,
            constraint: add_reg_key,
            operands: (vec![
                op_from(add_reg_row, 0, VirtualRegisterId(0)),
                op_from(add_reg_row, 1, VirtualRegisterId(3)),
                op_from(add_reg_row, 2, derived_ptr),
            ])
            .into(),
            implicit_uses: (add_reg_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_reg_row.implicit_defs.as_slice()).into(),
            clobbers: (add_reg_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    );
    with_escaped_mut.blocks[1].instructions.insert(
        4,
        SelectedInstruction {
            id: SelectedInstructionId(61),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: (vec![
                op_from(load64_row, 0, derived_ptr),
                op_from(load64_row, 1, aliased_load),
            ])
            .into(),
            implicit_uses: (load64_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load64_row.implicit_defs.as_slice()).into(),
            clobbers: (load64_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    );
    assert!(
        !hoist_loop_invariants(&mut with_escaped_mut, &env, vec_class, |_| 8, |_| false),
        "escaped @mutable structural parameter must refuse loop scalar promotion"
    );

    // Case 8: loop-internal `structural_bindings` reading the promoted `@mutable` parameter
    // via `WholeValue` must disqualify promotion (no writeback runs on backedges).
    let mut with_internal_sb = build_func(false, false, false);
    if let SelectedTerminator::ConditionalBranch { when_nonzero, .. } =
        &mut with_internal_sb.blocks[1].terminator
    {
        when_nonzero
            .structural_bindings
            .push(selected_instructions::SelectedStructuralBinding {
                semantic: operation_operands::values::AbstractStructuralBinding {
                    parameter: place_exit_param,
                    argument: terminal_psi::StructuralArgument::whole(
                        place_mut,
                        StructuralAccess::MutableBorrow,
                    ),
                },
                transport: selected_instructions::SelectedStructuralTransport::WholeValue {
                    argument: VirtualRegisterId(0),
                    source_byte_offset: 0,
                    destination: dst_slot,
                    byte_size: 8,
                    alignment: 8,
                },
                source_indices: vec![],
            });
    }
    assert!(
        !hoist_loop_invariants(&mut with_internal_sb, &env, vec_class, |_| 8, |_| false),
        "loop-internal WholeValue structural binding reading promoted param must disqualify promotion"
    );

    // Case 9: `early_clobber` operand on the loop load must disqualify promotion.
    let mut with_early_clobber = build_func(false, false, false);
    with_early_clobber.blocks[1].instructions[0].operands[1].early_clobber = true;
    assert!(
        !hoist_loop_invariants(&mut with_early_clobber, &env, vec_class, |_| 8, |_| false),
        "early_clobber load operand must disqualify loop scalar promotion"
    );
}

#[test]
fn licm_deduplicates_identical_byte_literals_by_content_and_hoists_before_barrier_with_local_host()
{
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use semantic_vocabulary::ObligationId;
    use target_vocabulary::{NativeByteLiteral, NativeFunctionPublication, NativePublicationFacts};

    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let image_address_key = keys.byte_literal_image_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let add16_key = keys.packed_add_i16x8_reg.unwrap();
    let compare_zero_key = keys.compare_i64_zero;
    let jump_key = keys.jump;
    let branch_key = keys.conditional_branch;
    let return_key = keys.return_unit;

    let i64_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
    let u128_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

    let image_address_row = environment.constraint(image_address_key).unwrap();
    let load128_row = environment.constraint(load128_key).unwrap();
    let add16_row = environment.constraint(add16_key).unwrap();
    let compare_zero_row = environment.constraint(compare_zero_key).unwrap();
    let branch_row = environment.constraint(branch_key).unwrap();

    let gpr_class = image_address_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let op_from = |row: &register_model::RegisterInstructionConstraint,
                   operand_index: usize,
                   register: VirtualRegisterId| SelectedOperand {
        operand: row.operands[operand_index].operand,
        virtual_register: register,
        access: row.operands[operand_index].access,
        class: row.operands[operand_index].class,
        fixed_view: row.operands[operand_index].fixed_view,
        tied_to: row.operands[operand_index].tied_to,
        early_clobber: row.operands[operand_index].early_clobber,
    };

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
        let counter_reg = VirtualRegisterId(0);
        let addr_first = VirtualRegisterId(1);
        let vec_first = VirtualRegisterId(2);
        let addr_second = VirtualRegisterId(3);
        let vec_second = VirtualRegisterId(4);
        let sum_reg = VirtualRegisterId(5);

        let mut first_addr_prov = SelectedInstructionProvenance::default();
        first_addr_prov.operations.push(op_first);
        first_addr_prov.work.push(WorkSettlement {
            site: PsiProvenance::Operation(op_first),
            units: 1,
        });

        let mut second_addr_prov = SelectedInstructionProvenance::default();
        second_addr_prov.operations.push(op_second);

        let mut add_prov = SelectedInstructionProvenance::default();
        add_prov.operations.push(op_add);

        let mut barrier_prov = SelectedInstructionProvenance::default();
        barrier_prov.operations.push(op_barrier);
        barrier_prov.obligations.push(ObligationId::new(1).unwrap());

        let virtual_registers = vec![
            VirtualRegister {
                id: counter_reg,
                class: gpr_class,
                scalar_type: i64_ty(),
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: addr_first,
                class: gpr_class,
                scalar_type: i64_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(10),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: vec_first,
                class: vec_class,
                scalar_type: u128_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(11),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: addr_second,
                class: gpr_class,
                scalar_type: i64_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(12),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: vec_second,
                class: vec_class,
                scalar_type: u128_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(13),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: sum_reg,
                class: vec_class,
                scalar_type: u128_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(14),
                    operand: 2,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let loop_instructions = vec![
            SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::ImageAddress {
                    reference: SelectedImageAddressReference::ByteLiteral {
                        operation: op_first,
                        place: place_first,
                    },
                },
                constraint: image_address_key,
                operands: vec![op_from(image_address_row, 0, addr_first)].into(),
                implicit_uses: (image_address_row.implicit_uses.as_slice()).into(),
                implicit_defs: (image_address_row.implicit_defs.as_slice()).into(),
                clobbers: (image_address_row.clobbers.as_slice()).into(),
                provenance: first_addr_prov,
            },
            SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                constraint: load128_key,
                operands: vec![
                    op_from(load128_row, 0, addr_first),
                    op_from(load128_row, 1, vec_first),
                ]
                .into(),
                implicit_uses: (load128_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load128_row.implicit_defs.as_slice()).into(),
                clobbers: (load128_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(12),
                kind: SelectedInstructionKind::ImageAddress {
                    reference: SelectedImageAddressReference::ByteLiteral {
                        operation: op_second,
                        place: place_second,
                    },
                },
                constraint: image_address_key,
                operands: vec![op_from(image_address_row, 0, addr_second)].into(),
                implicit_uses: (image_address_row.implicit_uses.as_slice()).into(),
                implicit_defs: (image_address_row.implicit_defs.as_slice()).into(),
                clobbers: (image_address_row.clobbers.as_slice()).into(),
                provenance: second_addr_prov,
            },
            SelectedInstruction {
                id: SelectedInstructionId(13),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                constraint: load128_key,
                operands: vec![
                    op_from(load128_row, 0, addr_second),
                    op_from(load128_row, 1, vec_second),
                ]
                .into(),
                implicit_uses: (load128_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load128_row.implicit_defs.as_slice()).into(),
                clobbers: (load128_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(14),
                kind: SelectedInstructionKind::PackedAddI16x8Reg,
                constraint: add16_key,
                operands: vec![
                    op_from(add16_row, 0, vec_first),
                    op_from(add16_row, 1, vec_second),
                    op_from(add16_row, 2, sum_reg),
                ]
                .into(),
                implicit_uses: (add16_row.implicit_uses.as_slice()).into(),
                implicit_defs: (add16_row.implicit_defs.as_slice()).into(),
                clobbers: (add16_row.clobbers.as_slice()).into(),
                provenance: add_prov,
            },
            SelectedInstruction {
                id: SelectedInstructionId(15),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: compare_zero_key,
                operands: vec![op_from(compare_zero_row, 0, counter_reg)].into(),
                implicit_uses: (compare_zero_row.implicit_uses.as_slice()).into(),
                implicit_defs: (compare_zero_row.implicit_defs.as_slice()).into(),
                clobbers: (compare_zero_row.clobbers.as_slice()).into(),
                provenance: barrier_prov,
            },
        ];

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: machine_id,
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::Jump,
                            constraint: jump_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            structural_case: None,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: loop_instructions,
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::ConditionalBranchNonZero,
                            constraint: branch_key,
                            operands: Default::default(),
                            implicit_uses: (branch_row.implicit_uses.as_slice()).into(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        when_nonzero: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            structural_case: None,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            work: Vec::new(),
                        },
                        when_zero: SelectedSuccessor {
                            block: SelectedBlockId(2),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(3).unwrap(),
                            psi_edge: Some(EdgeId::new(3).unwrap()),
                            structural_case: None,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: return_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(4).unwrap(),
                    },
                },
            ]),
        }
    };

    // Positive: identical literal bytes CSE to one preheader ImageAddress + one PackedLoad128,
    // and pre-barrier work provenance transfers to the surviving PackedAddI16x8Reg host without
    // crossing the obligation-bearing CompareI64Zero barrier.
    let identical_publication = make_publication([76u8; 16], 2, 2);
    let mut identical_function = build_loop_function();
    let identical_machine = FunctionMachineContext::baseline(&identical_function, &environment);
    assert!(
        hoist_invariants_for_machine(
            &identical_machine,
            &mut identical_function,
            &environment,
            vec_class,
            |_| 0,
            |_| false,
            LicmHoistOptions {
                publication: Some(&identical_publication),
                scratch: None,
            },
        ) == HoistOutcome::Changed
    );
    let preheader_image_count = identical_function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| {
            matches!(
                instruction.kind,
                SelectedInstructionKind::ImageAddress { .. }
            )
        })
        .count();
    let preheader_load_count = identical_function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| {
            matches!(
                instruction.kind,
                SelectedInstructionKind::PackedLoad128 { .. }
            )
        })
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
                SelectedInstructionKind::ImageAddress { .. }
                    | SelectedInstructionKind::PackedLoad128 { .. }
            )),
        "no ImageAddress or PackedLoad128 should remain inside the loop"
    );
    let host_add = identical_function.blocks[1]
        .instructions
        .iter()
        .find(|instruction| instruction.kind == SelectedInstructionKind::PackedAddI16x8Reg)
        .expect("PackedAddI16x8Reg host must survive in loop");
    assert_eq!(
        host_add.operands[0].virtual_register, host_add.operands[1].virtual_register,
        "both uses should read the single CSE-hoisted vector register"
    );
    assert_eq!(host_add.provenance.work.len(), 1);
    assert!(host_add.provenance.work_settles_only_claimed_sites());
    assert!(
        terminator_instruction(&identical_function.blocks[1].terminator)
            .provenance
            .work
            .is_empty(),
        "pre-barrier work provenance must not cross the obligation barrier onto the terminator"
    );

    // Negative control: distinct literal bytes must NOT CSE together (both hoist independently).
    let distinct_publication = make_publication([150u8; 16], 2, 2);
    let mut distinct_function = build_loop_function();
    let distinct_machine = FunctionMachineContext::baseline(&distinct_function, &environment);
    assert!(
        hoist_invariants_for_machine(
            &distinct_machine,
            &mut distinct_function,
            &environment,
            vec_class,
            |_| 0,
            |_| false,
            LicmHoistOptions {
                publication: Some(&distinct_publication),
                scratch: None,
            },
        ) == HoistOutcome::Changed
    );
    let distinct_load_count = distinct_function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| {
            matches!(
                instruction.kind,
                SelectedInstructionKind::PackedLoad128 { .. }
            )
        })
        .count();
    assert_eq!(
        distinct_load_count, 2,
        "distinct literal bytes must hoist independently without CSE"
    );
}
