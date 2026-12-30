// Predecessor CSR construction and backward worklist liveness solvers for cleanup passes.

use crate::selected_rewrites::vector_promotion::ScratchArena;

#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion::cleanup) struct DeadStoreWorklist {
    write_cursors: ScratchArena<usize>,
    pred_offsets: ScratchArena<usize>,
    pred_targets: ScratchArena<usize>,
    pending: ScratchArena<usize>,
    in_worklist: ScratchArena<bool>,
}

pub(in crate::selected_rewrites::vector_promotion::cleanup) fn build_predecessor_csr_into(
    block_count: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    write_cursors: &mut Vec<usize>,
    pred_offsets: &mut Vec<usize>,
    pred_targets: &mut Vec<usize>,
) {
    write_cursors.clear();
    write_cursors.resize(block_count, 0usize);
    for &target_block in succ_targets {
        write_cursors[target_block] += 1;
    }
    pred_offsets.clear();
    pred_offsets.reserve(block_count + 1);
    let mut running_offset = 0usize;
    for slot in write_cursors.iter_mut() {
        let count = *slot;
        *slot = running_offset;
        pred_offsets.push(running_offset);
        running_offset += count;
    }
    pred_offsets.push(running_offset);
    pred_targets.clear();
    pred_targets.resize(running_offset, 0usize);
    for block_index in 0..block_count {
        for &target_block in &succ_targets[succ_offsets[block_index]..succ_offsets[block_index + 1]]
        {
            let cursor = write_cursors[target_block];
            pred_targets[cursor] = block_index;
            write_cursors[target_block] = cursor + 1;
        }
    }
}

#[inline]
pub(in crate::selected_rewrites::vector_promotion::cleanup) fn update_dead_store_liveness_block(
    block_index: usize,
    words_per_block: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    block_edge_reads: &[u64],
    block_gen: &[u64],
    block_not_kill: &[u64],
    live_in: &mut [u64],
    live_out: &mut [u64],
    cur_out_row: &mut [u64],
) -> bool {
    let block_range = block_index * words_per_block..(block_index + 1) * words_per_block;
    cur_out_row.copy_from_slice(&block_edge_reads[block_range.clone()]);
    let succ_start = succ_offsets[block_index];
    let succ_end = succ_offsets[block_index + 1];
    for &succ_block in &succ_targets[succ_start..succ_end] {
        let succ_in = &live_in[succ_block * words_per_block..(succ_block + 1) * words_per_block];
        for (destination_word, &source_word) in cur_out_row.iter_mut().zip(succ_in.iter()) {
            *destination_word |= source_word;
        }
    }
    live_out[block_range.clone()].copy_from_slice(cur_out_row);
    let gen_row = &block_gen[block_range.clone()];
    let not_kill_row = &block_not_kill[block_range.clone()];
    let block_in = &mut live_in[block_range];
    let mut live_in_changed = false;
    for word_index in 0..words_per_block {
        let next_word = (cur_out_row[word_index] & not_kill_row[word_index]) | gen_row[word_index];
        if next_word != block_in[word_index] {
            block_in[word_index] = next_word;
            live_in_changed = true;
        }
    }
    live_in_changed
}

pub(in crate::selected_rewrites::vector_promotion::cleanup) fn solve_dead_store_liveness_worklist(
    block_count: usize,
    words_per_block: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    block_edge_reads: &[u64],
    block_gen: &[u64],
    block_not_kill: &[u64],
    live_in: &mut [u64],
    live_out: &mut [u64],
    cur_out_row: &mut [u64],
    scratch: &mut DeadStoreWorklist,
) {
    if block_count == 0 || words_per_block == 0 {
        return;
    }
    // Zero-allocation stack bitmask worklist for <= 64-block CFGs
    // (backported from `dead_local_stores.omg::solve_dead_local_store_liveness_worklist`).
    if block_count <= 64 {
        let mut pred_masks = [0u64; 64];
        for block_index in 0..block_count {
            let pred_bit = 1u64 << block_index;
            for &target_block in
                &succ_targets[succ_offsets[block_index]..succ_offsets[block_index + 1]]
            {
                pred_masks[target_block] |= pred_bit;
            }
        }
        let mut worklist = [0usize; 64];
        for (slot, block_index) in worklist[..block_count].iter_mut().enumerate() {
            *block_index = slot;
        }
        let mut worklist_len = block_count;
        let mut in_worklist_mask: u64 = if block_count == 64 {
            !0u64
        } else {
            (1u64 << block_count) - 1
        };
        while worklist_len > 0 {
            worklist_len -= 1;
            let block_index = worklist[worklist_len];
            in_worklist_mask &= !(1u64 << block_index);
            if update_dead_store_liveness_block(
                block_index,
                words_per_block,
                succ_offsets,
                succ_targets,
                block_edge_reads,
                block_gen,
                block_not_kill,
                live_in,
                live_out,
                cur_out_row,
            ) {
                let mut to_enqueue = pred_masks[block_index] & !in_worklist_mask;
                while to_enqueue != 0 {
                    let pred_block = to_enqueue.trailing_zeros() as usize;
                    let pred_bit = 1u64 << pred_block;
                    to_enqueue &= !pred_bit;
                    in_worklist_mask |= pred_bit;
                    worklist[worklist_len] = pred_block;
                    worklist_len += 1;
                }
            }
        }
        return;
    }

    let pred_offsets = scratch.pred_offsets.reset();
    let pred_targets = scratch.pred_targets.reset();
    build_predecessor_csr_into(
        block_count,
        succ_offsets,
        succ_targets,
        scratch.write_cursors.reset(),
        pred_offsets,
        pred_targets,
    );
    // Seed 0..block_count so LIFO pops visit blocks in reverse order first (1 pass on DAGs).
    let worklist = scratch.pending.reset();
    worklist.extend(0..block_count);
    let in_worklist = scratch.in_worklist.filled(block_count, true);
    while let Some(block_index) = worklist.pop() {
        in_worklist[block_index] = false;
        if update_dead_store_liveness_block(
            block_index,
            words_per_block,
            succ_offsets,
            succ_targets,
            block_edge_reads,
            block_gen,
            block_not_kill,
            live_in,
            live_out,
            cur_out_row,
        ) {
            for &pred_block in
                &pred_targets[pred_offsets[block_index]..pred_offsets[block_index + 1]]
            {
                if !in_worklist[pred_block] {
                    in_worklist[pred_block] = true;
                    worklist.push(pred_block);
                }
            }
        }
    }
}

pub(in crate::selected_rewrites::vector_promotion::cleanup) fn solve_protected_liveness_worklist(
    block_count: usize,
    words_per_block: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    pred_offsets: &[usize],
    pred_targets: &[usize],
    block_parameters: &[u64],
    protected_use_before_def: &[u64],
    protected_def: &[u64],
    protected_live_in: &mut [u64],
    protected_live_out: &mut [u64],
    worklist: &mut Vec<usize>,
    in_worklist: &mut [bool],
) {
    if block_count == 0 || words_per_block == 0 {
        return;
    }
    worklist.clear();
    worklist.extend(0..block_count);
    in_worklist.fill(true);
    while let Some(block_index) = worklist.pop() {
        in_worklist[block_index] = false;
        let block_row = block_index * words_per_block;
        let edge_start = succ_offsets[block_index];
        let edge_end = succ_offsets[block_index + 1];
        for &target_block in &succ_targets[edge_start..edge_end] {
            let target_row = target_block * words_per_block;
            for word_index in 0..words_per_block {
                let incoming = protected_live_in[target_row + word_index]
                    & !block_parameters[target_row + word_index];
                protected_live_out[block_row + word_index] |= incoming;
            }
        }
        let mut live_in_changed = false;
        for word_index in 0..words_per_block {
            let next_in = protected_use_before_def[block_row + word_index]
                | (protected_live_out[block_row + word_index]
                    & !protected_def[block_row + word_index]);
            let prev = protected_live_in[block_row + word_index];
            if (prev | next_in) != prev {
                protected_live_in[block_row + word_index] = prev | next_in;
                live_in_changed = true;
            }
        }
        if live_in_changed {
            for &pred_block in
                &pred_targets[pred_offsets[block_index]..pred_offsets[block_index + 1]]
            {
                if !in_worklist[pred_block] {
                    in_worklist[pred_block] = true;
                    worklist.push(pred_block);
                }
            }
        }
    }
}

#[cfg(test)]
mod liveness_worklist_tests {
    use super::*;
    use crate::selected_rewrites::vector_promotion::cleanup::*;
    use crate::selected_rewrites::vector_promotion::fixtures::*;

    #[test]
    fn dead_store_liveness_worklist_handles_loop_backedge_and_kills() {
        // CFG: 0 -> 1, 1 -> {2, 3}, 2 -> 1 (backedge), 3 -> {}
        // Block 0: no gen, no kill
        // Block 1: kills bit 1 (not_kill = !0b10), gen = 0
        // Block 2: gen = bit 0 | bit 1 (0b11), edge read = bit 2 (0b100), kills nothing
        // Block 3: gen = bit 3 (0b1000), edge read = 0
        let succ_offsets = [0usize, 1, 3, 4, 4];
        let succ_targets = [1usize, 2, 3, 1];
        let block_edge_reads = [0u64, 0, 0b100, 0];
        let block_gen = [0u64, 0, 0b11, 0b1000];
        let block_not_kill = [!0u64, !0b10u64, !0u64, !0u64];
        let mut live_in = vec![0u64; 4];
        let mut live_out = vec![0u64; 4];
        let mut cur = vec![0u64; 1];
        solve_dead_store_liveness_worklist(
            4,
            1,
            &succ_offsets,
            &succ_targets,
            &block_edge_reads,
            &block_gen,
            &block_not_kill,
            &mut live_in,
            &mut live_out,
            &mut cur,
            &mut DeadStoreWorklist::default(),
        );
        // Block 3: out=0, in=0b1000
        // Block 2: out=0b100 | in[1] = 0b1101, in = 0b1111
        // Block 1: out=in[2]|in[3] = 0b1111, in = (0b1111 & !0b10) = 0b1101
        // Block 0: out=in[1]=0b1101, in=0b1101
        assert_eq!(live_out, vec![0b1101, 0b1111, 0b1101, 0]);
        assert_eq!(live_in, vec![0b1101, 0b1101, 0b1111, 0b1000]);
    }

    #[test]
    fn dead_store_liveness_worklist_handles_large_csr_fallback() {
        // 66-block chain with a loop backedge 64 -> 1 and exit 64 -> 65 (exercises > 64 CSR path).
        let block_count = 66usize;
        let mut succ_offsets = Vec::with_capacity(block_count + 1);
        let mut succ_targets = Vec::new();
        for block in 0..block_count {
            succ_offsets.push(succ_targets.len());
            if block < 64 {
                succ_targets.push(block + 1);
            } else if block == 64 {
                succ_targets.push(1);
                succ_targets.push(65);
            }
        }
        succ_offsets.push(succ_targets.len());
        let block_edge_reads = vec![0u64; block_count];
        let mut block_gen = vec![0u64; block_count];
        let mut block_not_kill = vec![!0u64; block_count];
        block_not_kill[1] = !0b10u64;
        block_gen[64] = 0b11u64;
        block_gen[65] = 0b100u64;
        let mut live_in = vec![0u64; block_count];
        let mut live_out = vec![0u64; block_count];
        let mut cur = vec![0u64; 1];
        solve_dead_store_liveness_worklist(
            block_count,
            1,
            &succ_offsets,
            &succ_targets,
            &block_edge_reads,
            &block_gen,
            &block_not_kill,
            &mut live_in,
            &mut live_out,
            &mut cur,
            &mut DeadStoreWorklist::default(),
        );
        assert_eq!(live_in[65], 0b100);
        assert_eq!(live_out[64], 0b101);
        assert_eq!(live_in[64], 0b111);
        assert_eq!(live_out[1], 0b111);
        assert_eq!(live_in[1], 0b101);
        assert_eq!(live_in[0], 0b101);
    }

    #[test]
    fn protected_liveness_worklist_respects_block_params_and_backedges() {
        // CFG: 0 -> 1, 1 -> {2, 3}, 2 -> 1, 3 -> {}
        // Block 1 has block_param = bit 0 (blocks propagation of bit 0 across edges into 1).
        // Block 2 uses bit 0 and bit 1, pre-seeded live_out bit 2 (edge argument).
        // Block 1 defines bit 2.
        let succ_offsets = [0usize, 1, 3, 4, 4];
        let succ_targets = [1usize, 2, 3, 1];
        let mut pred_offsets = Vec::new();
        let mut pred_targets = Vec::new();
        build_predecessor_csr_into(
            4,
            &succ_offsets,
            &succ_targets,
            &mut Vec::new(),
            &mut pred_offsets,
            &mut pred_targets,
        );
        let block_parameters = [0u64, 0b001, 0, 0];
        let use_before_def = [0u64, 0, 0b011, 0b1000];
        let defs = [0u64, 0b100, 0, 0];
        let mut live_in = vec![0u64; 4];
        let mut live_out = vec![0u64, 0, 0b100, 0];
        let mut worklist = Vec::new();
        let mut in_worklist = vec![false; 4];
        solve_protected_liveness_worklist(
            4,
            1,
            &succ_offsets,
            &succ_targets,
            &pred_offsets,
            &pred_targets,
            &block_parameters,
            &use_before_def,
            &defs,
            &mut live_in,
            &mut live_out,
            &mut worklist,
            &mut in_worklist,
        );
        // Block 3: live_in = 0b1000
        // Block 1: receives bit 0,1,2 from 2 and bit 3 from 3 -> live_out[1] = 0b1111;
        //          defs bit 2 -> live_in[1] = 0b1011.
        // Incoming across edges into 1 masks out block_params[1] = 0b001 -> 0b1010.
        // Block 2: pre-seeded 0b100 | 0b1010 = 0b1110 -> live_in[2] = 0b1111.
        // Block 0: live_out[0] = 0b1010 -> live_in[0] = 0b1010.
        assert_eq!(live_out, vec![0b1010, 0b1111, 0b1110, 0]);
        assert_eq!(live_in, vec![0b1010, 0b1011, 0b1111, 0b1000]);
    }

    #[test]
    fn forward_split_store32_refuses_slot_escaping_on_successor_binding_or_borrowed_case() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let vec_class = env.constraint(packed_keys.shuffle_reg).unwrap().operands[0].class;
        let slot = LocalStorageSlotId::Structural {
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        };
        let target_b = semantic_vocabulary::BlockId::new(2).unwrap();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let ptr_v = VirtualRegisterId(0);
        let lo_v = VirtualRegisterId(1);
        let hi_v = VirtualRegisterId(2);
        let load_v = VirtualRegisterId(3);
        let param_v = VirtualRegisterId(4);
        let mk_op =
            |ordinal, vreg, access| plain_register_operand(ordinal, vreg, access, gpr_class);
        let mk_inst = |id, kind, constraint, operands| {
            plain_instruction(SelectedInstructionId(id), kind, constraint, operands)
        };
        let build_func = |escape_kind: u8| -> SelectedFunction {
            let mut bindings = Vec::new();
            let mut structural_case = None;
            if escape_kind == 1 {
                bindings.push(selected_instructions::SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        argument: semantic_vocabulary::ValueId::new(1).unwrap(),
                        parameter: semantic_vocabulary::ValueId::new(2).unwrap(),
                        scalar_type: u64_ty,
                    },
                    transport: selected_instructions::SelectedValueTransport::Registers {
                        argument: ptr_v,
                        parameter: param_v,
                    },
                });
            } else if escape_kind == 2 {
                structural_case = Some(selected_instructions::SelectedStructuralCaseEdge {
                    source: selected_instructions::SelectedCaseDispatchSource::Borrowed {
                        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                        pointer: ptr_v,
                        byte_size: 8,
                    },
                    case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                    case_tag: 0,
                    payloads: vec![],
                    cleanup_actions: vec![],
                });
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                        id: slot,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                    }],
                    ..empty_contracts(
                        semantic_vocabulary::MachineId::new(1).unwrap(),
                        vec![ptr_v, lo_v, hi_v, load_v, param_v]
                            .into_iter()
                            .map(|id| {
                                plain_virtual_register(id, gpr_class, u64_ty, scratch_origin(0, 0))
                            })
                            .collect(),
                    )
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![
                    block_from_raw_ids(
                        0,
                        1,
                        vec![
                            mk_inst(
                                0,
                                SelectedInstructionKind::FrameAddress {
                                    slot: FrameStorageSlotId::Local(slot).into(),
                                    byte_offset: 0,
                                },
                                keys.copy_i64,
                                vec![mk_op(0, ptr_v, RegisterOperandAccess::Def)].into(),
                            ),
                            mk_inst(
                                1,
                                SelectedInstructionKind::Store {
                                    byte_size: 4,
                                    byte_offset: 0,
                                },
                                keys.copy_i64,
                                vec![
                                    mk_op(0, ptr_v, RegisterOperandAccess::Use),
                                    mk_op(1, lo_v, RegisterOperandAccess::Use),
                                ]
                                .into(),
                            ),
                            mk_inst(
                                2,
                                SelectedInstructionKind::Store {
                                    byte_size: 4,
                                    byte_offset: 4,
                                },
                                keys.copy_i64,
                                vec![
                                    mk_op(0, ptr_v, RegisterOperandAccess::Use),
                                    mk_op(1, hi_v, RegisterOperandAccess::Use),
                                ]
                                .into(),
                            ),
                            mk_inst(
                                3,
                                SelectedInstructionKind::Load64 { byte_offset: 0 },
                                keys.copy_i64,
                                vec![
                                    mk_op(0, ptr_v, RegisterOperandAccess::Use),
                                    mk_op(1, load_v, RegisterOperandAccess::Def),
                                ]
                                .into(),
                            ),
                        ],
                        SelectedTerminator::Jump {
                            instruction: mk_inst(
                                4,
                                SelectedInstructionKind::Jump,
                                keys.jump,
                                vec![].into(),
                            ),
                            successor: selected_instructions::SelectedSuccessor {
                                block: SelectedBlockId(1),
                                psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                                source_target: target_b,
                                role: SelectedSuccessorRole::Semantic,
                                bindings,
                                structural_bindings: vec![],
                                structural_case,
                                work: vec![],
                            },
                        },
                    ),
                    selected_instructions::SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: selected_instructions::SelectedBlockOrigin::Source(target_b),
                        instructions: vec![],
                        terminator: return_terminator(
                            mk_inst(
                                5,
                                SelectedInstructionKind::ReturnUnit,
                                keys.return_unit,
                                vec![].into(),
                            ),
                            2,
                        ),
                    },
                ]
                .into(),
            }
        };

        // Positive control: non-escaping slot forwards the adjacent 32-bit stores into Load64.
        let target = SplitStoreTarget {
            environment: &env,
            keys: &keys,
            packed_keys: &packed_keys,
            vec128_class: vec_class,
            gpr64_class: gpr_class,
        };
        let mut non_escaping = build_func(0);
        let (mut next_i, mut next_v) = (100u32, 100u32);
        let forwarded = forward_split_store32_to_load64(
            &mut non_escaping,
            target,
            |_| false,
            &mut next_i,
            &mut next_v,
            |_| {},
        );
        assert_eq!(forwarded, vec![slot]);

        // Negative twins: escaping via successor register binding or borrowed structural_case
        // dispatch pointer must not forward or report the slot as non-escaping.
        for escape_kind in [1u8, 2u8] {
            let mut escaping = build_func(escape_kind);
            let (mut ni, mut nv) = (100u32, 100u32);
            let fwd = forward_split_store32_to_load64(
                &mut escaping,
                target,
                |_| false,
                &mut ni,
                &mut nv,
                |_| {},
            );
            assert!(
                fwd.is_empty(),
                "escape_kind {escape_kind} must block forwarding and non-escaping classification"
            );
        }
    }

    #[test]
    fn dead_local_store_cfg_fails_closed_when_slot_pointer_is_stored_as_value() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let slot = LocalStorageSlotId::Structural {
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        };
        let ptr_v = VirtualRegisterId(0);
        let dst_v = VirtualRegisterId(1);
        let val_v = VirtualRegisterId(2);
        let mk_op =
            |ordinal, vreg, access| plain_register_operand(ordinal, vreg, access, gpr_class);
        let mk_inst = |id, kind, operands| {
            plain_instruction(SelectedInstructionId(id), kind, keys.copy_i64, operands)
        };
        let mut func = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                }],
                ..empty_contracts(semantic_vocabulary::MachineId::new(1).unwrap(), vec![])
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block_from_raw_ids(
                0,
                1,
                vec![
                    mk_inst(
                        0,
                        SelectedInstructionKind::Store {
                            byte_size: 8,
                            byte_offset: 0,
                        },
                        vec![
                            mk_op(0, ptr_v, RegisterOperandAccess::Use),
                            mk_op(1, val_v, RegisterOperandAccess::Use),
                        ]
                        .into(),
                    ),
                    // Store `ptr_v` itself as the value into an unrelated pointer `dst_v`.
                    mk_inst(
                        1,
                        SelectedInstructionKind::Store {
                            byte_size: 8,
                            byte_offset: 0,
                        },
                        vec![
                            mk_op(0, dst_v, RegisterOperandAccess::Use),
                            mk_op(1, ptr_v, RegisterOperandAccess::Use),
                        ]
                        .into(),
                    ),
                ],
                return_terminator(
                    mk_inst(2, SelectedInstructionKind::ReturnUnit, Default::default()),
                    1,
                ),
            )]
            .into(),
        };

        let mut slot_sizes = SlotMap::new();
        slot_sizes.insert(slot, 8usize);
        let mut local_slots = FlatSet::new();
        local_slots.insert(slot);
        let mut frame_slot_pointer = StampMap::new();
        frame_slot_pointer.insert(ptr_v.0, (FrameStorageSlotId::Local(slot), 0));
        let edge_reads = FlatMap::new();
        let const_u64 = StampMap::new();
        let protected = StampMap::new();

        let removed = eliminate_dead_local_stores_cfg(
            &mut func,
            &slot_sizes,
            &local_slots,
            &frame_slot_pointer,
            &edge_reads,
            &const_u64,
            &protected,
        );
        assert!(
            !removed,
            "storing a local slot pointer as a value must keep prior stores to that slot live"
        );
    }

    #[test]
    fn collect_vreg_use_counts_includes_spill_references() {
        use selected_instructions::{
            SelectedFunctionContracts, SelectedLocalStorageSlot, SelectedMemoryAccess,
            SelectedMemoryAccessOrigin,
        };
        use semantic_vocabulary::{BlockId, MachineId, PlaceId};

        let integer_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| {
            plain_virtual_register(
                VirtualRegisterId(id),
                RegisterClassId(0),
                integer_type,
                origin,
            )
        };
        let function = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: LocalStorageSlotId::Spill {
                        register: VirtualRegisterId(1),
                    },
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(
                        LocalStorageSlotId::Spill {
                            register: VirtualRegisterId(1),
                        },
                    ),
                }],
                memory_accesses: vec![SelectedMemoryAccess {
                    instruction: SelectedInstructionId(5),
                    origin: SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap()),
                    place: PlaceId::new(1).unwrap(),
                    byte_offset: 0,
                    byte_count: 8,
                    role: SelectedMemoryAccessRole::WriteLocal {
                        slot: LocalStorageSlotId::Spill {
                            register: VirtualRegisterId(2),
                        },
                    },
                }],
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        mk_vreg(0, scratch_origin(1, 0)),
                        mk_vreg(1, scratch_origin(2, 0)),
                        mk_vreg(2, scratch_origin(3, 0)),
                        mk_vreg(
                            3,
                            VirtualRegisterOrigin::SpillAddress {
                                instruction: SelectedInstructionId(4),
                                register: VirtualRegisterId(0),
                            },
                        ),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: Vec::new().into(),
        };

        let counts = collect_vreg_use_counts(&function);
        assert_eq!(counts.get(0).copied(), Some(1));
        assert_eq!(counts.get(1).copied(), Some(1));
        assert_eq!(counts.get(2).copied(), Some(1));
        assert_eq!(counts.get(3).copied(), None);

        let used = collect_used_vregs(&function);
        assert!(used.contains(0));
        assert!(used.contains(1));
        assert!(used.contains(2));
        assert!(!used.contains(3));
    }

    #[test]
    fn fold_boolean_branches_respects_cross_block_and_non_flag_clobbers() {
        use register_environment::baseline_target_register_environment;
        use register_model::RegisterUnitId;
        use semantic_vocabulary::MachineId;
        use target::NativeTarget;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let flag_units = env
            .constraint(keys.compare_i64)
            .unwrap()
            .implicit_defs
            .clone();
        let non_flag_unit = RegisterUnitId(flag_units[0].0.wrapping_add(100));
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let integer_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let make_func = |succ_reads_flags: bool, insert_non_flag_clobber: bool| {
            let mut b0_insts = vec![SelectedInstruction {
                implicit_defs: (flag_units.clone()).into(),
                ..plain_instruction(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    (vec![plain_register_operand(
                        0,
                        VirtualRegisterId(0),
                        RegisterOperandAccess::Use,
                        gpr,
                    )])
                    .into(),
                )
            }];
            if insert_non_flag_clobber {
                b0_insts.push(SelectedInstruction {
                    implicit_defs: ([non_flag_unit]).into(),
                    ..plain_instruction(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::CopyI64,
                        keys.copy_i64,
                        (vec![
                            plain_register_operand(
                                0,
                                VirtualRegisterId(0),
                                RegisterOperandAccess::Use,
                                gpr,
                            ),
                            plain_register_operand(
                                1,
                                VirtualRegisterId(1),
                                RegisterOperandAccess::Def,
                                gpr,
                            ),
                        ])
                        .into(),
                    )
                });
            }
            let b0 = block_from_raw_ids(0, 1, b0_insts, jump_to(3, keys.jump, 1, 2, 1));
            let b1 = block_from_raw_ids(
                1,
                2,
                vec![if succ_reads_flags {
                    SelectedInstruction {
                        implicit_uses: (flag_units.clone()).into(),
                        ..plain_instruction(
                            SelectedInstructionId(4),
                            SelectedInstructionKind::MaterializeBooleanEqual,
                            keys.materialize_boolean,
                            (vec![plain_register_operand(
                                0,
                                VirtualRegisterId(2),
                                RegisterOperandAccess::Def,
                                gpr,
                            )])
                            .into(),
                        )
                    }
                } else {
                    SelectedInstruction {
                        implicit_defs: (flag_units.clone()).into(),
                        ..plain_instruction(
                            SelectedInstructionId(4),
                            SelectedInstructionKind::CompareI64Zero,
                            keys.compare_i64_zero,
                            (vec![plain_register_operand(
                                0,
                                VirtualRegisterId(0),
                                RegisterOperandAccess::Use,
                                gpr,
                            )])
                            .into(),
                        )
                    }
                }],
                return_terminator(
                    plain_instruction(
                        SelectedInstructionId(5),
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        (vec![plain_register_operand(
                            0,
                            VirtualRegisterId(2),
                            RegisterOperandAccess::Use,
                            gpr,
                        )])
                        .into(),
                    ),
                    2,
                ),
            );
            SelectedFunction {
                contracts: std::sync::Arc::new(empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        plain_virtual_register(
                            VirtualRegisterId(0),
                            gpr,
                            integer_type,
                            entry_origin(0, 1),
                        ),
                        plain_virtual_register(
                            VirtualRegisterId(1),
                            gpr,
                            integer_type,
                            scratch_origin(2, 1),
                        ),
                        plain_virtual_register(
                            VirtualRegisterId(2),
                            gpr,
                            integer_type,
                            scratch_origin(4, 0),
                        ),
                    ],
                )),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1].into(),
            }
        };

        let mut func_live = make_func(true, true);
        assert!(
            !fold_boolean_branches(&mut func_live, &env, |_| false),
            "must keep CompareI64Zero when successor reads flags even across a non-flag implicit def"
        );
        assert!(
            func_live.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero)
        );

        let mut func_dead = make_func(false, false);
        assert!(
            fold_boolean_branches(&mut func_dead, &env, |_| false),
            "should delete CompareI64Zero when every successor overwrites flags first"
        );
        assert!(
            !func_dead.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero)
        );
    }

    #[test]
    fn copy_prop_preserves_field_source_value_on_exact_arithmetic() {
        let mut facts = selected_instructions::SelectedPayloads::default();
        use optimization_core::AcceptedObligationFactIdentity;
        use register_environment::baseline_target_register_environment;
        use semantic_vocabulary::{
            IntegerSign, IntegerType, MachineId, ObligationId, PlaceId, ValueId,
        };
        let env = baseline_target_register_environment(target::NativeTarget::linux_x64())
            .expect("x86_64 register environment");
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let place = PlaceId::new(1).unwrap();
        let field_value = ValueId::new(1).unwrap();
        let parameter_value = ValueId::new(2).unwrap();
        let parameter_copy_value = ValueId::new(3).unwrap();
        let exact_sum_value = ValueId::new(4).unwrap();
        let wrap_sum_value = ValueId::new(5).unwrap();

        let use_op = |operand, virtual_register| {
            plain_register_operand(operand, virtual_register, RegisterOperandAccess::Use, gpr)
        };
        let def_op = |operand, virtual_register| {
            plain_register_operand(operand, virtual_register, RegisterOperandAccess::Def, gpr)
        };

        let v_abi_frag = VirtualRegisterId(0);
        let v_field_copy = VirtualRegisterId(1);
        let v_entry_parameter = VirtualRegisterId(2);
        let v_param_copy = VirtualRegisterId(3);
        let v_exact_sum = VirtualRegisterId(4);
        let v_wrap_sum = VirtualRegisterId(5);

        let block = block_from_raw_ids(
            0,
            1,
            vec![
                // CopyI64 from AbiTransport (no source_value) -> InstructionResult (field_value)
                plain_instruction(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    (vec![use_op(0, v_abi_frag), def_op(1, v_field_copy)]).into(),
                ),
                // CopyI64 from EntryParameter (param_value) -> InstructionResult (param_copy_value)
                plain_instruction(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    (vec![use_op(0, v_entry_parameter), def_op(1, v_param_copy)]).into(),
                ),
                // ExactAddI64(v_field_copy, v_param_copy -> v_exact_sum): // - v_field_copy must NOT be replaced by v_abi_frag (no source_value)
                // - v_param_copy SHOULD be replaced by v_entry_param (has source_value)
                plain_instruction(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::ExactAddI64 {
                        obligation: ObligationId::new(1).unwrap(),
                        accepted_fact: facts
                            .exact_facts
                            .push(AcceptedObligationFactIdentity::from_bytes([7u8; 32])),
                    },
                    keys.add_i64,
                    (vec![
                        use_op(0, v_field_copy),
                        use_op(1, v_param_copy),
                        def_op(2, v_exact_sum),
                    ])
                    .into(),
                ),
                // Non-exact BitwiseXorI64(v_field_copy, v_exact_sum -> v_wrap_sum): // - v_field_copy SHOULD still be replaced by v_abi_frag
                plain_instruction(
                    SelectedInstructionId(4),
                    SelectedInstructionKind::BitwiseXorI64,
                    keys.add_i64,
                    (vec![
                        use_op(0, v_field_copy),
                        use_op(1, v_exact_sum),
                        def_op(2, v_wrap_sum),
                    ])
                    .into(),
                ),
            ],
            return_terminator(
                plain_instruction(
                    SelectedInstructionId(5),
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    (vec![use_op(0, v_wrap_sum)]).into(),
                ),
                1,
            ),
        );

        let mut function = SelectedFunction {
            contracts: std::sync::Arc::new(empty_contracts(
                MachineId::new(1).unwrap(),
                vec![
                    plain_virtual_register(
                        v_abi_frag,
                        gpr,
                        u64_ty,
                        VirtualRegisterOrigin::AbiTransport {
                            instruction: SelectedInstructionId(0),
                            place,
                            byte_offset: 0,
                        },
                    ),
                    plain_virtual_register(
                        v_field_copy,
                        gpr,
                        u64_ty,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: field_value,
                        },
                    ),
                    plain_virtual_register(
                        v_entry_parameter,
                        gpr,
                        u64_ty,
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: parameter_value,
                            parameter_index: 0,
                        },
                    ),
                    plain_virtual_register(
                        v_param_copy,
                        gpr,
                        u64_ty,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(2),
                            source_value: parameter_copy_value,
                        },
                    ),
                    plain_virtual_register(
                        v_exact_sum,
                        gpr,
                        u64_ty,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(3),
                            source_value: exact_sum_value,
                        },
                    ),
                    plain_virtual_register(
                        v_wrap_sum,
                        gpr,
                        u64_ty,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(4),
                            source_value: wrap_sum_value,
                        },
                    ),
                ],
            )),
            entry_block: SelectedBlockId(0),
            blocks: vec![block].into(),
        };

        dce_and_copy_prop(
            &mut function,
            &SlotMap::new(),
            &FlatSet::new(),
            &FlatMap::new(),
            |_| false,
            |_| false,
        );

        let exact_add = function.blocks[0]
            .instructions
            .iter()
            .find(|inst| matches!(inst.kind, SelectedInstructionKind::ExactAddI64 { .. }))
            .expect("ExactAddI64 must survive");
        assert_eq!(
            exact_add.operands[0].virtual_register, v_field_copy,
            "copy propagation must not strip field source_value from ExactAddI64"
        );
        assert_eq!(
            exact_add.operands[1].virtual_register, v_param_copy,
            "copy propagation must not substitute a distinct source_value into ExactAddI64"
        );
        let wrap_add = function.blocks[0]
            .instructions
            .iter()
            .find(|inst| inst.kind == SelectedInstructionKind::BitwiseXorI64)
            .expect("BitwiseXorI64 must survive");
        assert_eq!(
            wrap_add.operands[0].virtual_register, v_abi_frag,
            "copy propagation should still forward AbiTransport copies into non-exact BitwiseXorI64"
        );

        // When the copy carries the same Stage-04 source_value, forwarding into ExactAddI64 succeeds.
        std::sync::Arc::make_mut(&mut function.contracts).virtual_registers
            [v_param_copy.0 as usize]
            .origin = VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(2),
            source_value: parameter_value,
        };
        dce_and_copy_prop(
            &mut function,
            &SlotMap::new(),
            &FlatSet::new(),
            &FlatMap::new(),
            |_| false,
            |_| false,
        );
        let exact_add = function.blocks[0]
            .instructions
            .iter()
            .find(|inst| matches!(inst.kind, SelectedInstructionKind::ExactAddI64 { .. }))
            .expect("ExactAddI64 must survive");
        assert_eq!(
            exact_add.operands[1].virtual_register, v_entry_parameter,
            "copy propagation should forward same-source_value copies into ExactAddI64"
        );
    }

    #[test]
    fn fold_boolean_branches_does_not_move_work_across_barrier_or_trap() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{
            SelectedBlockId, SelectedInstructionId, SelectedInstructionKind,
            SelectedInstructionProvenance,
        };
        use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, OperationId, ScalarType};
        use target::NativeTarget;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
        let gpr = cmp0_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let build = |with_fence: bool| {
            let op_id = OperationId::new(1).unwrap();
            let mut cmp_prov = SelectedInstructionProvenance::default();
            cmp_prov.extend_operations([op_id]);
            cmp_prov.push_work(WorkSettlement {
                site: PsiProvenance::Operation(op_id),
                units: 1,
            });
            let mut instructions = vec![SelectedInstruction {
                provenance: cmp_prov,
                ..instruction_from_constraint_row(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    (vec![plain_register_operand(
                        0,
                        VirtualRegisterId(0),
                        RegisterOperandAccess::Use,
                        gpr,
                    )])
                    .into(),
                    cmp0_row,
                )
            }];
            if with_fence {
                instructions.push(instruction_without_operands(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::AtomicFence,
                    keys.jump,
                ));
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![plain_virtual_register(
                        VirtualRegisterId(0),
                        gpr,
                        u64_ty,
                        entry_origin(0, 1),
                    )],
                )),
                entry_block: SelectedBlockId(0),
                blocks: vec![block_from_raw_ids(
                    0,
                    1,
                    instructions,
                    return_unit_terminator(3, keys.return_unit, 1),
                )]
                .into(),
            }
        };

        let mut clean = build(false);
        assert!(
            fold_boolean_branches(&mut clean, &env, |_| false),
            "dead work-bearing CompareI64Zero without barrier should fold onto Return"
        );
        assert!(clean.blocks[0].instructions.is_empty());

        let mut fenced = build(true);
        assert!(
            !fold_boolean_branches(&mut fenced, &env, |_| false),
            "dead work-bearing CompareI64Zero must not move work across AtomicFence"
        );
        assert_eq!(fenced.blocks[0].instructions.len(), 2);
    }

    #[test]
    fn fold_boolean_branches_preserves_case_dispatch_continuation_and_early_clobber() {
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{
            SelectedBlockId, SelectedInstructionId, SelectedInstructionKind, SelectedOperand,
            SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
        };
        use semantic_vocabulary::{BlockId, IntegerSign, IntegerType, MachineId, ScalarType};
        use target::NativeTarget;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
        let mat_row = env.constraint(keys.materialize_boolean).unwrap();
        let cb_row = env.constraint(keys.conditional_branch).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();
        let gpr = cmp_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let build = |mat_kind: SelectedInstructionKind,
                     when_zero_role: SelectedSuccessorRole,
                     cmp_early_clobber: bool| {
            let v_a = VirtualRegisterId(0);
            let v_b = VirtualRegisterId(1);
            let v_flag = VirtualRegisterId(2);
            SelectedFunction {
                contracts: std::sync::Arc::new(empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        plain_virtual_register(v_a, gpr, u64_ty, entry_origin(0, 1)),
                        plain_virtual_register(v_b, gpr, u64_ty, entry_origin(1, 2)),
                        plain_virtual_register(v_flag, gpr, u64_ty, scratch_origin(2, 0)),
                    ],
                )),
                entry_block: SelectedBlockId(0),
                blocks: vec![
                    block_from_raw_ids(
                        0,
                        1,
                        vec![
                            instruction_from_constraint_row(
                                SelectedInstructionId(1),
                                SelectedInstructionKind::CompareI64,
                                keys.compare_i64,
                                (vec![
                                    SelectedOperand {
                                        operand: 0,
                                        virtual_register: v_a,
                                        access: RegisterOperandAccess::Use,
                                        class: gpr,
                                        fixed_view: None,
                                        tied_to: None,
                                        early_clobber: cmp_early_clobber,
                                    },
                                    plain_register_operand(1, v_b, RegisterOperandAccess::Use, gpr),
                                ])
                                .into(),
                                cmp_row,
                            ),
                            instruction_from_constraint_row(
                                SelectedInstructionId(2),
                                mat_kind,
                                keys.materialize_boolean,
                                (vec![plain_register_operand(
                                    0,
                                    v_flag,
                                    RegisterOperandAccess::Def,
                                    gpr,
                                )])
                                .into(),
                                mat_row,
                            ),
                            instruction_from_constraint_row(
                                SelectedInstructionId(3),
                                SelectedInstructionKind::CompareI64Zero,
                                keys.compare_i64_zero,
                                (vec![plain_register_operand(
                                    0,
                                    v_flag,
                                    RegisterOperandAccess::Use,
                                    gpr,
                                )])
                                .into(),
                                cmp0_row,
                            ),
                        ],
                        SelectedTerminator::ConditionalBranch {
                            instruction: instruction_from_constraint_row(
                                SelectedInstructionId(4),
                                SelectedInstructionKind::ConditionalBranchNonZero,
                                keys.conditional_branch,
                                Default::default(),
                                cb_row,
                            ),
                            when_nonzero: successor_from_raw_ids(1, 2, 1),
                            when_zero: SelectedSuccessor {
                                role: when_zero_role,
                                psi_edge: None,
                                block: SelectedBlockId(2),
                                source_target: BlockId::new(3).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                        },
                    ),
                    block_from_raw_ids(
                        1,
                        2,
                        Vec::new(),
                        return_terminator(
                            instruction_from_constraint_row(
                                SelectedInstructionId(5),
                                SelectedInstructionKind::ReturnUnit,
                                keys.return_unit,
                                Default::default(),
                                ret_row,
                            ),
                            2,
                        ),
                    ),
                    block_from_raw_ids(
                        2,
                        3,
                        Vec::new(),
                        return_terminator(
                            instruction_from_constraint_row(
                                SelectedInstructionId(6),
                                SelectedInstructionKind::ReturnUnit,
                                keys.return_unit,
                                Default::default(),
                                ret_row,
                            ),
                            3,
                        ),
                    ),
                ]
                .into(),
            }
        };

        // Positive: Semantic successor folds to ConditionalBranchU64LessThan.
        let mut semantic = build(
            SelectedInstructionKind::MaterializeBooleanU64LessThan,
            SelectedSuccessorRole::Semantic,
            false,
        );
        assert!(fold_boolean_branches(&mut semantic, &env, |_| false));
        assert!(matches!(
            semantic.blocks[0].terminator,
            SelectedTerminator::ConditionalBranchU64LessThan { .. }
        ));

        // Negative: CaseDispatchContinuation successor must not rewrite to ConditionalBranchU64LessThan.
        let mut case_dispatch = build(
            SelectedInstructionKind::MaterializeBooleanU64LessThan,
            SelectedSuccessorRole::CaseDispatchContinuation,
            false,
        );
        assert!(
            !fold_boolean_branches(&mut case_dispatch, &env, |_| false),
            "CaseDispatchContinuation successor must stay on ConditionalBranch"
        );
        assert!(matches!(
            case_dispatch.blocks[0].terminator,
            SelectedTerminator::ConditionalBranch { .. }
        ));

        // Negative: early_clobber on CompareI64 must block LessOrEqual operand swap.
        let mut early_clobber = build(
            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
            SelectedSuccessorRole::Semantic,
            true,
        );
        assert!(
            !fold_boolean_branches(&mut early_clobber, &env, |_| false),
            "early_clobber on CompareI64 must block LessOrEqual operand-swap branch fold"
        );
    }

    #[test]
    fn entry_pre_escape_and_call_arg_escape_preserve_live_stores_and_reloads() {
        use register_model::{RegisterClassId, RegisterConstraintKey, RegisterViewId};
        use semantic_vocabulary::{
            IntegerSign, IntegerType, MachineId, OperationId, PlaceId, ScalarType, ValueId,
        };

        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let gpr = RegisterClassId(0);
        let mk_op = |operand: u16, reg: u32, access: RegisterOperandAccess| {
            plain_register_operand(operand, VirtualRegisterId(reg), access, gpr)
        };
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            plain_instruction(
                SelectedInstructionId(id),
                kind,
                RegisterConstraintKey::instruction(1),
                operands.into(),
            )
        };
        let mk_vreg = |id: u32, inst_id: u32| {
            plain_virtual_register(
                VirtualRegisterId(id),
                gpr,
                u64_ty,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(inst_id),
                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                },
            )
        };

        // 1. Untracked fixed-view CopyI64 in entry block must clamp first_escape so
        //    a live first store read through the copied pointer is NOT deleted.
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };
        let mut pinned_dst = mk_op(1, 3, RegisterOperandAccess::Def);
        pinned_dst.fixed_view = Some(RegisterViewId(0));
        let mut entry_func = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                }],
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        mk_vreg(0, 0),
                        mk_vreg(1, 1),
                        mk_vreg(2, 2),
                        mk_vreg(3, 4),
                        mk_vreg(4, 5),
                        mk_vreg(5, 7),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block_from_raw_ids(
                0,
                1,
                vec![
                    mk_inst(
                        0,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot).into(),
                            byte_offset: 0,
                        },
                        vec![mk_op(0, 0, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        1,
                        SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(11),
                        },
                        vec![mk_op(0, 1, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(22),
                        },
                        vec![mk_op(0, 2, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 1, RegisterOperandAccess::Use),
                        ],
                    ),
                    mk_inst(
                        4,
                        SelectedInstructionKind::CopyI64,
                        vec![mk_op(0, 0, RegisterOperandAccess::Use), pinned_dst],
                    ),
                    mk_inst(
                        5,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        vec![
                            mk_op(0, 3, RegisterOperandAccess::Use),
                            mk_op(1, 4, RegisterOperandAccess::Def),
                        ],
                    ),
                    mk_inst(
                        6,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 2, RegisterOperandAccess::Use),
                        ],
                    ),
                    mk_inst(
                        7,
                        SelectedInstructionKind::WrappingAddI64,
                        vec![
                            mk_op(0, 4, RegisterOperandAccess::Use),
                            mk_op(1, 2, RegisterOperandAccess::Use),
                            mk_op(2, 5, RegisterOperandAccess::Def),
                        ],
                    ),
                ],
                return_terminator(
                    mk_inst(
                        8,
                        SelectedInstructionKind::ReturnScalar,
                        vec![mk_op(0, 5, RegisterOperandAccess::Use)],
                    ),
                    1,
                ),
            )]
            .into(),
        };
        let mut slot_sizes = SlotMap::new();
        slot_sizes.insert(slot, 8);
        let mut frame_slot_pointer = StampMap::new();
        frame_slot_pointer.insert(0, (FrameStorageSlotId::Local(slot), 0));
        let const_u64 = StampMap::new();
        let protected = StampMap::new();
        assert!(
            !eliminate_entry_block_dead_zero_init(
                &mut DseScratch::default(),
                &mut entry_func,
                &slot_sizes,
                &frame_slot_pointer,
                |_| false,
                &const_u64,
                &protected,
            ),
            "untracked fixed-view CopyI64 must prevent pre-escape entry DSE from deleting live store"
        );
        assert_eq!(
            entry_func.blocks[0]
                .instructions
                .iter()
                .filter(|i| matches!(i.kind, SelectedInstructionKind::Store { .. }))
                .count(),
            2
        );

        // 2. Passing a local slot address to a call must mark the slot escaped so
        //    a later store through an unknown returned pointer invalidates cached
        //    frame loads of that slot.
        let mut call_escape_func = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                }],
                ..empty_contracts(
                    MachineId::new(2).unwrap(),
                    vec![
                        mk_vreg(0, 0),
                        mk_vreg(1, 1),
                        mk_vreg(2, 2),
                        mk_vreg(3, 3),
                        mk_vreg(4, 5),
                        mk_vreg(5, 6),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block_from_raw_ids(
                0,
                1,
                vec![
                    mk_inst(
                        0,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot).into(),
                            byte_offset: 0,
                        },
                        vec![mk_op(0, 0, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        1,
                        SelectedInstructionKind::CallScalar {
                            target: selected_instructions::SelectedCallTarget::Machine(
                                MachineId::new(3).unwrap(),
                            ),
                        },
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 1, RegisterOperandAccess::Def),
                        ],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 2, RegisterOperandAccess::Def),
                        ],
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(99),
                        },
                        vec![mk_op(0, 3, RegisterOperandAccess::Def)],
                    ),
                    // Store through `v1` (returned by the call that received `&slot`).
                    mk_inst(
                        4,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        vec![
                            mk_op(0, 1, RegisterOperandAccess::Use),
                            mk_op(1, 3, RegisterOperandAccess::Use),
                        ],
                    ),
                    // Reload from `v0` must NOT reuse `v2`!
                    mk_inst(
                        5,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 4, RegisterOperandAccess::Def),
                        ],
                    ),
                    mk_inst(
                        6,
                        SelectedInstructionKind::WrappingAddI64,
                        vec![
                            mk_op(0, 2, RegisterOperandAccess::Use),
                            mk_op(1, 4, RegisterOperandAccess::Use),
                            mk_op(2, 5, RegisterOperandAccess::Def),
                        ],
                    ),
                ],
                return_terminator(
                    mk_inst(
                        7,
                        SelectedInstructionKind::ReturnScalar,
                        vec![mk_op(0, 5, RegisterOperandAccess::Use)],
                    ),
                    1,
                ),
            )]
            .into(),
        };
        dce_and_copy_prop(
            &mut call_escape_func,
            &slot_sizes,
            &FlatSet::new(),
            &FlatMap::new(),
            |_| false,
            |_| false,
        );
        let load_count = call_escape_func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count();
        assert_eq!(
            load_count, 2,
            "slot passed to a call must be marked escaped so a later pointer store invalidates cached frame loads"
        );
    }
}
