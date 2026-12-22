// Positive and negative twin tests for constant-offset multi-tap loads
// (`slice[index + offset]`) and branchless `SelectI64` (min/max/clamp and
// general compare+select) across x86-64 (AVX-512 -> AVX2 -> AVX/SSE) and
// AArch64 NEON.

use super::*;
use optimization_core::AcceptedObligationFactIdentity;
use selected_instructions::{
    SelectI64Condition, SelectedInstructionKind as Kind,
    instructions::{IntegerBinary512, SseIntegerOp},
};
use semantic_vocabulary::ObligationId;
use target::{TargetProfile, X86FeatureSet, X86TargetFeature};

struct LoopFixtureBuilder {
    function: SelectedFunction,
    structural: LegalizedStructuralContract,
    constraints: SelectedConstraintKeys,
    catalog: PreparedRegisterConstraintCatalog,
    gpr_class: RegisterClassId,
    u64_type: ScalarType,
    provenance: SelectedInstructionProvenance,
    next_inst_id: u32,
}

impl LoopFixtureBuilder {
    fn new(target: NativeTarget, alias_src_with_dst: bool, constant_limit: Option<u64>) -> Self {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let constraints = env.selected_keys().clone();
        let catalog = env.constraints().clone();
        let gpr_class = row(&catalog, constraints.add_i64).unwrap().operands[0].class;
        let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let owner_op = OperationId::new(1).unwrap();
        let provenance =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![owner_op],
                edges: Vec::new(),
                work: Vec::new(),
                obligations: Vec::new(),
                values: Vec::new(),
            });

        let dst_place = PlaceId::new(1).unwrap();
        let src_a_place = if alias_src_with_dst {
            dst_place
        } else {
            PlaceId::new(2).unwrap()
        };
        let src_b_place = PlaceId::new(3).unwrap();
        let src_c_place = PlaceId::new(4).unwrap();

        // v0 = dst_ptr, v1 = src_a_ptr, v2 = src_b_ptr, v3 = src_c_ptr, v4 = limit, v5 = iv
        let virtual_registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: u64_type,
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: dst_place,
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: u64_type,
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: src_a_place,
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: u64_type,
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: src_b_place,
                    parameter_index: 2,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                scalar_type: u64_type,
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: src_c_place,
                    parameter_index: 3,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(4),
                scalar_type: u64_type,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 4,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(5),
                scalar_type: u64_type,
                class: gpr_class,
                origin: VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(0),
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let mut next_inst_id = 1u32;
        let mut alloc = || {
            let id = SelectedInstructionId(next_inst_id);
            next_inst_id += 1;
            id
        };

        let header_src = BlockId::new(1).unwrap();
        let body_src = BlockId::new(2).unwrap();
        let exit_src = BlockId::new(3).unwrap();
        let enter_edge = EdgeId::new(1).unwrap();
        let exit_edge = EdgeId::new(2).unwrap();
        let return_edge = EdgeId::new(4).unwrap();

        let compare_inst = match constant_limit {
            Some(bound) => build_inst(
                alloc(),
                Kind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(u128::from(bound)),
                },
                constraints.compare_i64_immediate,
                &[VirtualRegisterId(5)],
                &catalog,
                provenance.clone(),
            )
            .unwrap(),
            None => build_inst(
                alloc(),
                Kind::CompareI64,
                constraints.compare_i64,
                &[VirtualRegisterId(5), VirtualRegisterId(4)],
                &catalog,
                provenance.clone(),
            )
            .unwrap(),
        };
        let branch_inst = build_inst(
            alloc(),
            Kind::ConditionalBranchU64LessThan,
            constraints.conditional_branch,
            &[],
            &catalog,
            provenance.clone(),
        )
        .unwrap();
        let header_block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(header_src),
            instructions: vec![compare_inst],
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: branch_inst,
                when_less: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    source_target: body_src,
                    psi_edge: Some(enter_edge),
                    role: SelectedSuccessorRole::Semantic,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_not_less: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    source_target: exit_src,
                    psi_edge: Some(exit_edge),
                    role: SelectedSuccessorRole::Semantic,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let body_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(body_src),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: build_inst(
                    alloc(),
                    Kind::ReturnUnit,
                    constraints.return_unit,
                    &[],
                    &catalog,
                    provenance.clone(),
                )
                .unwrap(),
                psi_return_edge: return_edge,
            },
        };
        let exit_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(exit_src),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: build_inst(
                    alloc(),
                    Kind::ReturnUnit,
                    constraints.return_unit,
                    &[],
                    &catalog,
                    provenance.clone(),
                )
                .unwrap(),
                psi_return_edge: return_edge,
            },
        };

        let structural = LegalizedStructuralContract {
            result: None,
            structural_types: Default::default(),
            parameters: vec![
                make_structural_param(1, 0, StructuralAccess::MutableBorrow, 1),
                make_structural_param(2, 1, StructuralAccess::SharedBorrow, 2),
                make_structural_param(3, 2, StructuralAccess::SharedBorrow, 2),
                make_structural_param(4, 3, StructuralAccess::SharedBorrow, 2),
            ],
            structural_places: Vec::new(),
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
        };

        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: Some(structural.clone()),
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
            blocks: vec![header_block, body_block, exit_block].into(),
        };

        Self {
            function,
            structural,
            constraints,
            catalog,
            gpr_class,
            u64_type,
            provenance,
            next_inst_id,
        }
    }

    fn alloc_inst(&mut self) -> SelectedInstructionId {
        let id = SelectedInstructionId(self.next_inst_id);
        self.next_inst_id += 1;
        id
    }

    fn push_gpr(&mut self, inst: SelectedInstructionId, operand: u16) -> VirtualRegisterId {
        let id = VirtualRegisterId(self.function.virtual_registers.len() as u32);
        self.function.virtual_registers.push(VirtualRegister {
            id,
            scalar_type: self.u64_type,
            class: self.gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst,
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        id
    }

    fn emit_body(
        &mut self,
        kind: Kind,
        key: RegisterConstraintKey,
        inputs: &[VirtualRegisterId],
        defines_output: bool,
    ) -> (SelectedInstructionId, Option<VirtualRegisterId>) {
        let inst_id = self.alloc_inst();
        let mut operands = inputs.to_vec();
        let output = if defines_output {
            let out_reg = self.push_gpr(inst_id, operands.len() as u16);
            operands.push(out_reg);
            Some(out_reg)
        } else {
            None
        };
        let inst = build_inst(
            inst_id,
            kind,
            key,
            &operands,
            &self.catalog,
            self.provenance.clone(),
        )
        .unwrap();
        self.function.blocks[1].instructions.push(inst);
        (inst_id, output)
    }

    fn record_load_access(
        &mut self,
        instruction: SelectedInstructionId,
        place: PlaceId,
        byte_size: u32,
        extent: Option<u64>,
    ) {
        let role = match extent {
            Some(bound) => SelectedMemoryAccessRole::ReadIndexedPrimitive {
                index: ValueId::new(2).unwrap(),
                stride: byte_size,
                extent: Some(bound),
                obligation: ObligationId::new(1).unwrap(),
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
            },
            None => SelectedMemoryAccessRole::ReadPlace,
        };
        self.function.memory_accesses.push(SelectedMemoryAccess {
            instruction,
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place,
            byte_offset: 0,
            byte_count: byte_size,
            role,
        });
    }

    fn record_store_access(
        &mut self,
        instruction: SelectedInstructionId,
        place: PlaceId,
        byte_size: u32,
    ) {
        self.function.memory_accesses.push(SelectedMemoryAccess {
            instruction,
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place,
            byte_offset: 0,
            byte_count: byte_size,
            role: SelectedMemoryAccessRole::WritePlace,
        });
    }

    fn finish_backedge(&mut self, iv_next: VirtualRegisterId) {
        let jump_inst = build_inst(
            self.alloc_inst(),
            Kind::Jump,
            self.constraints.jump,
            &[],
            &self.catalog,
            self.provenance.clone(),
        )
        .unwrap();
        self.function.blocks[1].terminator = SelectedTerminator::Jump {
            instruction: jump_inst,
            successor: SelectedSuccessor {
                block: SelectedBlockId(0),
                source_target: BlockId::new(1).unwrap(),
                psi_edge: Some(EdgeId::new(3).unwrap()),
                role: SelectedSuccessorRole::Semantic,
                bindings: vec![SelectedValueBinding {
                    semantic: ValueBinding {
                        parameter: ValueId::new(2).unwrap(),
                        argument: ValueId::new(9).unwrap(),
                        scalar_type: self.u64_type,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: iv_next,
                        parameter: VirtualRegisterId(5),
                    },
                }],
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };
    }

    fn into_parts(
        self,
    ) -> (
        SelectedFunction,
        LegalizedStructuralContract,
        SelectedConstraintKeys,
        PreparedRegisterConstraintCatalog,
    ) {
        (
            self.function,
            self.structural,
            self.constraints,
            self.catalog,
        )
    }
}

/// Builds a 3-tap i32 stencil: `dst[index] = src[index] + src[index + 1] + src[index + 2]`.
fn build_multi_tap_stencil_fixture(
    target: NativeTarget,
    alias_src_with_dst: bool,
    constant_limit: Option<u64>,
    source_extent: Option<u64>,
) -> (
    SelectedFunction,
    LegalizedStructuralContract,
    SelectedConstraintKeys,
    PreparedRegisterConstraintCatalog,
) {
    let mut builder = LoopFixtureBuilder::new(target, alias_src_with_dst, constant_limit);
    let dst_ptr = VirtualRegisterId(0);
    let src_ptr = if alias_src_with_dst {
        VirtualRegisterId(0)
    } else {
        VirtualRegisterId(1)
    };
    let index_reg = VirtualRegisterId(5);
    let dst_place = PlaceId::new(1).unwrap();
    let src_place = if alias_src_with_dst {
        dst_place
    } else {
        PlaceId::new(2).unwrap()
    };

    let load_key = builder.constraints.scaled_indexed_load.unwrap();
    let store_key = builder.constraints.store_indexed.unwrap();

    // tap 0: src[index]
    let (load0_id, tap0) = builder.emit_body(
        Kind::LoadIndexed {
            byte_offset: 0,
            byte_size: 4,
            scale: 4,
            signed: true,
        },
        load_key,
        &[src_ptr, index_reg],
        true,
    );
    builder.record_load_access(load0_id, src_place, 4, source_extent);

    // index_plus_1 = ExactAddI64Immediate(index, 1) (shared with backedge IV increment)
    let (_, index_plus_1) = builder.emit_body(
        Kind::ExactAddI64Immediate {
            immediate: IntegerValue::Unsigned(1),
            obligation: ObligationId::new(1).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
        },
        builder.constraints.add_i64_immediate,
        &[index_reg],
        true,
    );
    let index_plus_1 = index_plus_1.unwrap();

    // tap 1: src[index + 1]
    let (load1_id, tap1) = builder.emit_body(
        Kind::LoadIndexed {
            byte_offset: 0,
            byte_size: 4,
            scale: 4,
            signed: true,
        },
        load_key,
        &[src_ptr, index_plus_1],
        true,
    );
    builder.record_load_access(load1_id, src_place, 4, source_extent);

    // index_plus_2 = ExactAddI64Immediate(index, 2)
    let (_, index_plus_2) = builder.emit_body(
        Kind::ExactAddI64Immediate {
            immediate: IntegerValue::Unsigned(2),
            obligation: ObligationId::new(2).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([2; 32]),
        },
        builder.constraints.add_i64_immediate,
        &[index_reg],
        true,
    );
    let index_plus_2 = index_plus_2.unwrap();

    // tap 2: src[index + 2]
    let (load2_id, tap2) = builder.emit_body(
        Kind::LoadIndexed {
            byte_offset: 0,
            byte_size: 4,
            scale: 4,
            signed: true,
        },
        load_key,
        &[src_ptr, index_plus_2],
        true,
    );
    builder.record_load_access(load2_id, src_place, 4, source_extent);

    // sum = (tap0 + tap1) + tap2
    let (_, sum01) = builder.emit_body(
        Kind::WrappingAddI64,
        builder.constraints.add_i64,
        &[tap0.unwrap(), tap1.unwrap()],
        true,
    );
    let (_, sum012) = builder.emit_body(
        Kind::WrappingAddI64,
        builder.constraints.add_i64,
        &[sum01.unwrap(), tap2.unwrap()],
        true,
    );

    // dst[index] = sum012
    let (store_id, _) = builder.emit_body(
        Kind::StoreIndexed {
            byte_offset: 0,
            byte_size: 4,
            scale: 4,
        },
        store_key,
        &[dst_ptr, index_reg, sum012.unwrap()],
        false,
    );
    builder.record_store_access(store_id, dst_place, 4);

    builder.finish_backedge(index_plus_1);
    builder.into_parts()
}

/// Builds a clamp loop: `dst[index] = min(max(src[index], 0), 100)` using `CompareI64Immediate` + `SelectI64`.
fn build_clamp_select_fixture(
    target: NativeTarget,
    constant_limit: Option<u64>,
) -> (
    SelectedFunction,
    LegalizedStructuralContract,
    SelectedConstraintKeys,
    PreparedRegisterConstraintCatalog,
) {
    let mut builder = LoopFixtureBuilder::new(target, false, constant_limit);
    let dst_ptr = VirtualRegisterId(0);
    let src_ptr = VirtualRegisterId(1);
    let index_reg = VirtualRegisterId(5);
    let load_key = builder.constraints.scaled_indexed_load.unwrap();
    let store_key = builder.constraints.store_indexed.unwrap();
    let select_key = builder.constraints.select_i64.unwrap();

    let (load_id, loaded) = builder.emit_body(
        Kind::LoadIndexed {
            byte_offset: 0,
            byte_size: 4,
            scale: 4,
            signed: true,
        },
        load_key,
        &[src_ptr, index_reg],
        true,
    );
    builder.record_load_access(load_id, PlaceId::new(2).unwrap(), 4, None);
    let loaded = loaded.unwrap();

    let (_, zero_reg) = builder.emit_body(
        Kind::MaterializeI64 {
            value: IntegerValue::Signed(0),
        },
        builder.constraints.materialize_i64,
        &[],
        true,
    );
    let zero_reg = zero_reg.unwrap();

    // clamped_lo = loaded > 0 ? loaded : 0
    builder.emit_body(
        Kind::CompareI64Immediate {
            immediate: IntegerValue::Signed(0),
        },
        builder.constraints.compare_i64_immediate,
        &[loaded],
        false,
    );
    let (_, clamped_lo) = builder.emit_body(
        Kind::SelectI64 {
            condition: SelectI64Condition::I64GreaterThan,
        },
        select_key,
        &[loaded, zero_reg],
        true,
    );
    let clamped_lo = clamped_lo.unwrap();

    let (_, hundred_reg) = builder.emit_body(
        Kind::MaterializeI64 {
            value: IntegerValue::Signed(100),
        },
        builder.constraints.materialize_i64,
        &[],
        true,
    );
    let hundred_reg = hundred_reg.unwrap();

    // clamped = clamped_lo < 100 ? clamped_lo : 100
    builder.emit_body(
        Kind::CompareI64Immediate {
            immediate: IntegerValue::Signed(100),
        },
        builder.constraints.compare_i64_immediate,
        &[clamped_lo],
        false,
    );
    let (_, clamped) = builder.emit_body(
        Kind::SelectI64 {
            condition: SelectI64Condition::I64LessThan,
        },
        select_key,
        &[clamped_lo, hundred_reg],
        true,
    );

    let (store_id, _) = builder.emit_body(
        Kind::StoreIndexed {
            byte_offset: 0,
            byte_size: 4,
            scale: 4,
        },
        store_key,
        &[dst_ptr, index_reg, clamped.unwrap()],
        false,
    );
    builder.record_store_access(store_id, PlaceId::new(1).unwrap(), 4);

    let (_, iv_next) = builder.emit_body(
        Kind::WrappingAddI64Immediate { offset: 1 },
        builder.constraints.add_i64_immediate,
        &[index_reg],
        true,
    );
    builder.finish_backedge(iv_next.unwrap());
    builder.into_parts()
}

/// Builds a general conditional select loop: `dst[index] = (a[index] > 10) ? b[index] : c[index]`.
/// When `poison_high_bits` is true, adds an unextended `WrappingAddI64` before the compare so
/// high bits are unknown and vectorization must fail closed.
fn build_general_select_fixture(
    target: NativeTarget,
    byte_size: u8,
    poison_high_bits: bool,
) -> (
    SelectedFunction,
    LegalizedStructuralContract,
    SelectedConstraintKeys,
    PreparedRegisterConstraintCatalog,
) {
    let mut builder = LoopFixtureBuilder::new(target, false, Some(64));
    let dst_ptr = VirtualRegisterId(0);
    let src_a_ptr = VirtualRegisterId(1);
    let src_b_ptr = VirtualRegisterId(2);
    let src_c_ptr = VirtualRegisterId(3);
    let index_reg = VirtualRegisterId(5);
    let load_key = builder.constraints.scaled_indexed_load.unwrap();
    let store_key = builder.constraints.store_indexed.unwrap();
    let select_key = builder.constraints.select_i64.unwrap();

    let (load_a_id, value_a) = builder.emit_body(
        Kind::LoadIndexed {
            byte_offset: 0,
            byte_size,
            scale: byte_size,
            signed: true,
        },
        load_key,
        &[src_a_ptr, index_reg],
        true,
    );
    builder.record_load_access(
        load_a_id,
        PlaceId::new(2).unwrap(),
        u32::from(byte_size),
        None,
    );
    let mut compared_value = value_a.unwrap();

    let (load_b_id, value_b) = builder.emit_body(
        Kind::LoadIndexed {
            byte_offset: 0,
            byte_size,
            scale: byte_size,
            signed: true,
        },
        load_key,
        &[src_b_ptr, index_reg],
        true,
    );
    builder.record_load_access(
        load_b_id,
        PlaceId::new(3).unwrap(),
        u32::from(byte_size),
        None,
    );

    let (load_c_id, value_c) = builder.emit_body(
        Kind::LoadIndexed {
            byte_offset: 0,
            byte_size,
            scale: byte_size,
            signed: true,
        },
        load_key,
        &[src_c_ptr, index_reg],
        true,
    );
    builder.record_load_access(
        load_c_id,
        PlaceId::new(4).unwrap(),
        u32::from(byte_size),
        None,
    );

    if poison_high_bits {
        // Unextended wrapping add leaves bits above the lane width undefined for 64-bit compare.
        let (_, poisoned) = builder.emit_body(
            Kind::WrappingAddI64,
            builder.constraints.add_i64,
            &[compared_value, value_b.unwrap()],
            true,
        );
        compared_value = poisoned.unwrap();
    }

    builder.emit_body(
        Kind::CompareI64Immediate {
            immediate: IntegerValue::Signed(10),
        },
        builder.constraints.compare_i64_immediate,
        &[compared_value],
        false,
    );
    let (_, selected) = builder.emit_body(
        Kind::SelectI64 {
            condition: SelectI64Condition::I64GreaterThan,
        },
        select_key,
        &[value_b.unwrap(), value_c.unwrap()],
        true,
    );

    let (store_id, _) = builder.emit_body(
        Kind::StoreIndexed {
            byte_offset: 0,
            byte_size,
            scale: byte_size,
        },
        store_key,
        &[dst_ptr, index_reg, selected.unwrap()],
        false,
    );
    builder.record_store_access(store_id, PlaceId::new(1).unwrap(), u32::from(byte_size));

    let (_, iv_next) = builder.emit_body(
        Kind::WrappingAddI64Immediate { offset: 1 },
        builder.constraints.add_i64_immediate,
        &[index_reg],
        true,
    );
    builder.finish_backedge(iv_next.unwrap());
    builder.into_parts()
}

fn run_autovec(
    function: &mut SelectedFunction,
    structural: &LegalizedStructuralContract,
    isa: LoopIsa,
    target: NativeTarget,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) {
    vectorize_scalar_loops(
        function,
        Some(structural),
        LoopPass::Selection {
            allow_vector128_copy: true,
            isa,
        },
        target,
        constraints,
        catalog,
    )
    .unwrap();
    verify_selected_function_invariants_with_scratch(
        function,
        &mut SelectedInvariantScratch::new(),
    )
    .unwrap();
}

#[test]
fn multi_tap_stencil_vectorizes_across_x86_widths_and_aarch64_neon() {
    // 1. x86-64 AVX-512 (ZMM): emits PackedLoadInteger512 (tap 0) and PackedLoad512 { byte_offset: 4 / 8 }.
    let (mut zmm_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::linux_x64(), false, Some(64), Some(66));
    run_autovec(
        &mut zmm_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx512f),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let zmm_kinds: Vec<Kind> = zmm_fn.instructions().map(|inst| inst.kind).collect();
    assert!(
        zmm_kinds.contains(&Kind::PackedLoadInteger512 { lane_bytes: 4 }),
        "expected tap-0 ZMM load"
    );
    assert!(
        zmm_kinds.contains(&Kind::PackedLoad512 { byte_offset: 4 }),
        "expected tap-1 ZMM load at byte_offset 4"
    );
    assert!(
        zmm_kinds.contains(&Kind::PackedLoad512 { byte_offset: 8 }),
        "expected tap-2 ZMM load at byte_offset 8"
    );
    assert!(
        zmm_kinds.contains(&Kind::PackedStoreInteger512 { lane_bytes: 4 }),
        "expected ZMM store"
    );

    // 2. x86-64 AVX2 (YMM): emits PackedLoad256Indexed with exact SIB displacements 0, 4, 8.
    let (mut avx2_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::linux_x64(), false, None, None);
    run_autovec(
        &mut avx2_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx2),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let avx2_kinds: Vec<Kind> = avx2_fn.instructions().map(|inst| inst.kind).collect();
    for expected_offset in [0, 4, 8] {
        assert!(
            avx2_kinds.contains(&Kind::PackedLoad256Indexed {
                byte_offset: expected_offset,
                scale: 4,
            }),
            "expected AVX2 tap load at byte_offset {expected_offset}"
        );
    }

    // 3. x86-64 SSE2 (XMM): emits PackedLoad128Indexed with exact SIB displacements 0, 4, 8.
    let (mut sse_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::linux_x64(), false, None, None);
    run_autovec(
        &mut sse_fn,
        &structural,
        LoopIsa::for_target(Some(TargetProfile::LinuxX64), X86FeatureSet::EMPTY),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let sse_kinds: Vec<Kind> = sse_fn.instructions().map(|inst| inst.kind).collect();
    for expected_offset in [0, 4, 8] {
        assert!(
            sse_kinds.contains(&Kind::PackedLoad128Indexed {
                byte_offset: expected_offset,
                scale: 4,
            }),
            "expected SSE tap load at byte_offset {expected_offset}"
        );
    }

    // 4. AArch64 NEON: pre-biases tap pointers with AddressOffset { byte_offset: 4 / 8 }
    //    and emits PackedLoad128Indexed / PackedLoad128.
    let (mut neon_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::macos_arm64(), false, None, None);
    run_autovec(
        &mut neon_fn,
        &structural,
        LoopIsa::Neon,
        NativeTarget::macos_arm64(),
        &constraints,
        &catalog,
    );
    let neon_kinds: Vec<Kind> = neon_fn.instructions().map(|inst| inst.kind).collect();
    assert!(
        neon_kinds.contains(&Kind::AddressOffset { byte_offset: 4 }),
        "expected NEON preheader tap-1 bias"
    );
    assert!(
        neon_kinds.contains(&Kind::AddressOffset { byte_offset: 8 }),
        "expected NEON preheader tap-2 bias"
    );
    assert!(
        neon_kinds.iter().any(|kind| matches!(
            kind,
            Kind::PackedLoad128Indexed { .. } | Kind::PackedLoad128 { .. }
        )),
        "expected NEON packed loads"
    );
}

#[test]
fn multi_tap_stencil_rejects_out_of_bounds_and_aliasing_offsets_fail_closed() {
    // Negative twin 1: fixed extent 16 with loop limit 16 and tap +2 (16 + 2 = 18 > 16) -> REJECT.
    let (mut oob_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::linux_x64(), false, Some(16), Some(16));
    let before_oob = oob_fn.clone();
    run_autovec(
        &mut oob_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx2),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    assert_eq!(
        oob_fn, before_oob,
        "out-of-bounds multi-tap offset must fail closed without mutating the loop"
    );

    // Positive twin 1: fixed extent 16 with loop limit 14 and tap +2 (14 + 2 = 16 <= 16) -> ACCEPT.
    let (mut in_bounds_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::linux_x64(), false, Some(14), Some(16));
    let initial_blocks = in_bounds_fn.blocks.len();
    run_autovec(
        &mut in_bounds_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx2),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    assert!(
        in_bounds_fn.blocks.len() > initial_blocks,
        "in-bounds multi-tap offset (14 + 2 <= 16) should vectorize"
    );

    // Negative twin 2: same-slice self-read with offset k != 0 (`dst[i] = dst[i] + dst[i+1] + dst[i+2]`) -> REJECT.
    for (target, isa) in [
        (
            NativeTarget::linux_x64(),
            LoopIsa::for_target(
                Some(TargetProfile::LinuxX64),
                X86FeatureSet::from_feature(X86TargetFeature::Avx2),
            ),
        ),
        (NativeTarget::macos_arm64(), LoopIsa::Neon),
    ] {
        let (mut alias_fn, structural, constraints, catalog) =
            build_multi_tap_stencil_fixture(target, true, Some(64), Some(66));
        let before_alias = alias_fn.clone();
        run_autovec(
            &mut alias_fn,
            &structural,
            isa,
            target,
            &constraints,
            &catalog,
        );
        assert_eq!(
            alias_fn, before_alias,
            "aliasing multi-tap self-read must fail closed on {target:?}"
        );
    }
}

#[test]
fn branchless_select_clamp_lowers_across_avx512_avx2_sse41_and_neon() {
    // 1. x86-64 AVX-512: MaxSignedDword + MinSignedDword on ZMM.
    let (mut zmm_fn, structural, constraints, catalog) =
        build_clamp_select_fixture(NativeTarget::linux_x64(), Some(64));
    run_autovec(
        &mut zmm_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx512f),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let zmm_kinds: Vec<Kind> = zmm_fn.instructions().map(|inst| inst.kind).collect();
    assert!(zmm_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: IntegerBinary512::MaxSignedDword,
    }));
    assert!(zmm_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: IntegerBinary512::MinSignedDword,
    }));

    // 2. x86-64 AVX2: PackedMaxI32x8Reg + PackedMinI32x8Reg on YMM.
    let (mut avx2_fn, structural, constraints, catalog) =
        build_clamp_select_fixture(NativeTarget::linux_x64(), Some(64));
    run_autovec(
        &mut avx2_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx2),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let avx2_kinds: Vec<Kind> = avx2_fn.instructions().map(|inst| inst.kind).collect();
    assert!(avx2_kinds.contains(&Kind::PackedMaxI32x8Reg));
    assert!(avx2_kinds.contains(&Kind::PackedMinI32x8Reg));

    // 3. x86-64 SSE4.1: PackedSseBinary128Reg Max/MinDoublewordsSigned on XMM.
    let (mut sse41_fn, structural, constraints, catalog) =
        build_clamp_select_fixture(NativeTarget::linux_x64(), Some(64));
    run_autovec(
        &mut sse41_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Sse4_1),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let sse41_kinds: Vec<Kind> = sse41_fn.instructions().map(|inst| inst.kind).collect();
    assert!(sse41_kinds.contains(&Kind::PackedSseBinary128Reg {
        operation: SseIntegerOp::MaxDoublewordsSigned,
    }));
    assert!(sse41_kinds.contains(&Kind::PackedSseBinary128Reg {
        operation: SseIntegerOp::MinDoublewordsSigned,
    }));

    // 4. Negative twin: x86-64 baseline SSE2 (no SSE4.1) rejects i32 min/max fail-closed.
    let (mut sse2_fn, structural, constraints, catalog) =
        build_clamp_select_fixture(NativeTarget::linux_x64(), Some(64));
    let before_sse2 = sse2_fn.clone();
    run_autovec(
        &mut sse2_fn,
        &structural,
        LoopIsa::for_target(Some(TargetProfile::LinuxX64), X86FeatureSet::EMPTY),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    assert_eq!(
        sse2_fn, before_sse2,
        "baseline SSE2 without SSE4.1 must not emit pminsd/pmaxsd"
    );

    // 5. AArch64 NEON: PackedMaxI32x4Reg + PackedMinI32x4Reg.
    let (mut neon_fn, structural, constraints, catalog) =
        build_clamp_select_fixture(NativeTarget::macos_arm64(), Some(64));
    run_autovec(
        &mut neon_fn,
        &structural,
        LoopIsa::Neon,
        NativeTarget::macos_arm64(),
        &constraints,
        &catalog,
    );
    let neon_kinds: Vec<Kind> = neon_fn.instructions().map(|inst| inst.kind).collect();
    assert!(neon_kinds.contains(&Kind::PackedMaxI32x4Reg));
    assert!(neon_kinds.contains(&Kind::PackedMinI32x4Reg));
}

#[test]
fn branchless_general_select_vectorizes_on_x86_and_neon_and_rejects_unproved_high_bits() {
    // 1. AArch64 NEON i32 select: PackedCmpGtI32x4Reg + PackedBitSelectI16x8Reg (bsl).
    let (mut neon_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::macos_arm64(), 4, false);
    run_autovec(
        &mut neon_fn,
        &structural,
        LoopIsa::Neon,
        NativeTarget::macos_arm64(),
        &constraints,
        &catalog,
    );
    let neon_kinds: Vec<Kind> = neon_fn.instructions().map(|inst| inst.kind).collect();
    assert!(neon_kinds.contains(&Kind::PackedCmpGtI32x4Reg));
    assert!(neon_kinds.contains(&Kind::PackedBitSelectI16x8Reg));

    // 2. x86-64 AVX-512/AVX2 i32 select cleanly descends to 128-bit AVX (PackedCmpGtI32x4Reg + PackedBitSelectI16x8Reg).
    let (mut x86_i32_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::linux_x64(), 4, false);
    run_autovec(
        &mut x86_i32_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx512f),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let x86_i32_kinds: Vec<Kind> = x86_i32_fn.instructions().map(|inst| inst.kind).collect();
    assert!(x86_i32_kinds.contains(&Kind::PackedCmpGtI32x4Reg));
    assert!(x86_i32_kinds.contains(&Kind::PackedBitSelectI16x8Reg));

    // 3. x86-64 AVX2 i16 select stays at 256-bit (PackedCmpGtI16x16Reg + And/AndNot/Or).
    let (mut x86_i16_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::linux_x64(), 2, false);
    run_autovec(
        &mut x86_i16_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx2),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let x86_i16_kinds: Vec<Kind> = x86_i16_fn.instructions().map(|inst| inst.kind).collect();
    assert!(x86_i16_kinds.contains(&Kind::PackedCmpGtI16x16Reg));
    assert!(x86_i16_kinds.contains(&Kind::PackedAndU8x32Reg));
    assert!(x86_i16_kinds.contains(&Kind::PackedAndNotU8x32Reg));
    assert!(x86_i16_kinds.contains(&Kind::PackedOrU8x32Reg));

    // 4. Negative twin: x86-64 baseline SSE2 (no AVX) rejects general select fail-closed.
    let (mut sse2_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::linux_x64(), 4, false);
    let before_sse2 = sse2_fn.clone();
    run_autovec(
        &mut sse2_fn,
        &structural,
        LoopIsa::for_target(Some(TargetProfile::LinuxX64), X86FeatureSet::EMPTY),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    assert_eq!(
        sse2_fn, before_sse2,
        "baseline SSE2 without AVX must reject VEX compare+select fail-closed"
    );

    // 5. Negative twin: comparing a value with unproved high bits (unextended WrappingAddI64) fails closed.
    let (mut poisoned_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::macos_arm64(), 4, true);
    let before_poisoned = poisoned_fn.clone();
    run_autovec(
        &mut poisoned_fn,
        &structural,
        LoopIsa::Neon,
        NativeTarget::macos_arm64(),
        &constraints,
        &catalog,
    );
    assert_eq!(
        poisoned_fn, before_poisoned,
        "comparing unextended 64-bit wrapping sum must fail closed"
    );

    // 6. x86-64 AVX-512F + AVX-512DQ i32 select emits 512-bit ZMM compare + blend.
    let (mut zmm_i32_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::linux_x64(), 4, false);
    run_autovec(
        &mut zmm_i32_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx512f).with(X86TargetFeature::Avx512dq),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let zmm_i32_kinds: Vec<Kind> = zmm_i32_fn.instructions().map(|inst| inst.kind).collect();
    assert!(zmm_i32_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::CmpGtSignedDword,
    }));
    assert!(zmm_i32_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::And,
    }));
    assert!(zmm_i32_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::AndNot,
    }));
    assert!(zmm_i32_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::Or,
    }));

    // 7. x86-64 AVX-512BW i16 select emits 512-bit ZMM compare + blend without requiring AVX-512DQ.
    let (mut zmm_i16_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::linux_x64(), 2, false);
    run_autovec(
        &mut zmm_i16_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx512bw),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let zmm_i16_kinds: Vec<Kind> = zmm_i16_fn.instructions().map(|inst| inst.kind).collect();
    assert!(zmm_i16_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::CmpGtSignedWord,
    }));
    assert!(zmm_i16_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::And,
    }));
}
