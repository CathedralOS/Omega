use super::*;

/// Fold addressing arithmetic directly into target Load/Store addressing modes:
/// 1. `FrameAddress(Local(slot), off1)` + `AddressOffset(off2)` -> `FrameAddress(Local(slot), off1 + off2)`
/// 2. `AddressOffset(base, off1)` + `Load*`/`Store`/`PackedLoad*`/`PackedStore*`/`AddressOffset`
///    -> direct `[base, #off1 + off2]` when aligned and in range for the target ISA.
/// 3. `FrameAddress(Local(slot), off1)` + `Load{8,16,32,64}`/`Store(1|2|4|8)`/`PackedLoad128`/`PackedStore128`
///    -> direct `Load{8,16,32,64}Frame`/`Store{8,16,32}Frame`/`Store64`/`PackedLoad128Frame`/`PackedStore128Frame`
///    (direct `[sp, #imm]` / `disp(%rsp)` frame access).
/// 4. `ShiftLeftI64Immediate(scale)` + `WrappingAddI64`/`ByteViewAddress` + `Load{8,16,32,64} { byte_offset: 0 }`
///    -> `Load{8,16,32,64}Indexed` (`ldr [base, idx, lsl #scale]`).
///
/// Subsequent `dce_and_copy_prop` removes the now-dead `FrameAddress`, `AddressOffset`,
/// `ShiftLeftI64Immediate`, and address-addition instructions.
pub(super) fn fold_load_store_addressing_modes(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> bool {
    let arch = environment.physical().model().architecture;

    let local_slot_info: HashMap<LocalStorageSlotId, (u32, u16)> = function
        .local_storage_slots
        .iter()
        .map(|s| (s.id, (s.byte_size, s.alignment)))
        .collect();

    // Protect instructions belonging to NormalizedForeignCall operations and
    // primitive-local establishment pairs referenced by `SelectedMemoryAccessRole::AddressLocal`.
    let mut protected_foreign_ops: Vec<semantic_vocabulary::OperationId> = function
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
            )
        })
        .flat_map(|inst| inst.provenance.operations.iter().copied())
        .collect();
    protected_foreign_ops.sort_unstable();
    protected_foreign_ops.dedup();

    let has_calls = !function.calls.is_empty();
    let mut protected_address_ops: Vec<semantic_vocabulary::OperationId> = if has_calls {
        function
            .memory_accesses
            .iter()
            .filter(|ma| matches!(ma.role, SelectedMemoryAccessRole::AddressLocal { .. }))
            .filter_map(|ma| match ma.origin {
                selected_instructions::SelectedMemoryAccessOrigin::Operation(op) => Some(op),
                _ => None,
            })
            .collect()
    } else {
        Vec::new()
    };
    protected_address_ops.sort_unstable();
    protected_address_ops.dedup();

    // Protect `StructuralObservation` loads: `liveness::edge_values::case_payload`
    // requires signed case-payload observation loads in `EdgeTransfer` blocks to
    // remain 2-operand `Load8`/`Load16`/`Load32` instructions rather than
    // `Load*Frame` or `Load*Indexed`.
    let protected_structural_obs_insts: HashSet<SelectedInstructionId> = function
        .virtual_registers
        .iter()
        .filter_map(|r| match r.origin {
            VirtualRegisterOrigin::StructuralObservation { instruction, .. } => Some(instruction),
            _ => None,
        })
        .collect();

    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|v| v.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut new_vregs: Vec<VirtualRegister> = Vec::new();
    let u64_type =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 type"));

    let mut alloc_scratch = |inst_id: SelectedInstructionId, operand: u16| -> VirtualRegisterId {
        let id = VirtualRegisterId(next_vreg_id);
        next_vreg_id += 1;
        new_vregs.push(VirtualRegister {
            id,
            scalar_type: u64_type,
            class: gpr64_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_id,
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        id
    };

    let mut changed = false;

    for _pass in 0..3 {
        let mut pass_changed = false;

        // Global single-def SSA maps (safe across blocks because `!multi_def_vregs`
        // guarantees single definition and SSA dominance guarantees the base register
        // cannot be redefined on any path from the producer to any use of the result).
        let mut global_frame_addr: HashMap<VirtualRegisterId, (LocalStorageSlotId, u32)> =
            HashMap::new();
        let mut global_addr_off: HashMap<VirtualRegisterId, (VirtualRegisterId, u32)> =
            HashMap::new();
        let mut global_shift_left: HashMap<VirtualRegisterId, (VirtualRegisterId, u8)> =
            HashMap::new();
        let mut global_add_pair: HashMap<
            VirtualRegisterId,
            (VirtualRegisterId, VirtualRegisterId),
        > = HashMap::new();

        for block in &function.blocks {
            for inst in &block.instructions {
                match inst.kind {
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(local),
                        byte_offset,
                    } if inst.operands.len() == 1 => {
                        let dst = inst.operands[0].virtual_register;
                        if !multi_def_vregs.contains(&dst) {
                            global_frame_addr.insert(dst, (local, byte_offset));
                        }
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if base != dst
                            && !multi_def_vregs.contains(&dst)
                            && !multi_def_vregs.contains(&base)
                        {
                            global_addr_off.insert(dst, (base, byte_offset));
                        }
                    }
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if inst.operands.len() == 2 && matches!(shift, 1..=3) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if src != dst
                            && !multi_def_vregs.contains(&dst)
                            && !multi_def_vregs.contains(&src)
                        {
                            global_shift_left.insert(dst, (src, shift));
                        }
                    }
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ByteViewAddress
                        if inst.operands.len() == 3 =>
                    {
                        let a = inst.operands[0].virtual_register;
                        let b = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if a != dst
                            && b != dst
                            && !multi_def_vregs.contains(&dst)
                            && !multi_def_vregs.contains(&a)
                            && !multi_def_vregs.contains(&b)
                        {
                            global_add_pair.insert(dst, (a, b));
                        }
                    }
                    _ => {}
                }
            }
        }

        let offset_admitted = |combined: u32, scale: u32, allow_unscaled_255: bool| -> bool {
            match arch {
                target::Architecture::Aarch64 => {
                    (combined.is_multiple_of(scale) && combined / scale <= 4095)
                        || (allow_unscaled_255 && combined <= 255)
                }
                target::Architecture::X86_64 => combined <= i32::MAX as u32,
                target::Architecture::Wasm32 | target::Architecture::Wasm64 => false,
            }
        };

        for block in &mut function.blocks {
            // Track implicit register units (e.g. x86-64 `condition_flags`) live after
            // each instruction so rewriting into a frame form that clobbers flags never
            // interferes with a compare-to-branch window.
            let mut live_implicit_after: Vec<Vec<register_model::RegisterUnitId>> =
                vec![Vec::new(); block.instructions.len()];
            {
                let mut live: Vec<register_model::RegisterUnitId> =
                    selected_instructions::terminator_instruction(&block.terminator)
                        .implicit_uses
                        .clone();
                for (i, inst) in block.instructions.iter().enumerate().rev() {
                    live_implicit_after[i] = live.clone();
                    live.retain(|u| !inst.implicit_defs.contains(u) && !inst.clobbers.contains(u));
                    for &u in &inst.implicit_uses {
                        if !live.contains(&u) {
                            live.push(u);
                        }
                    }
                }
            }

            // Local per-block maps also cover multi-def vregs safely within one block.
            let mut local_frame_addr: HashMap<VirtualRegisterId, (LocalStorageSlotId, u32)> =
                HashMap::new();
            let mut local_addr_off: HashMap<VirtualRegisterId, (VirtualRegisterId, u32)> =
                HashMap::new();
            let mut local_shift_left: HashMap<VirtualRegisterId, (VirtualRegisterId, u8)> =
                HashMap::new();
            let mut local_add_pair: HashMap<
                VirtualRegisterId,
                (VirtualRegisterId, VirtualRegisterId),
            > = HashMap::new();

            for (inst_idx, inst) in block.instructions.iter_mut().enumerate() {
                let live_after = &live_implicit_after[inst_idx];
                let clobbers_live_unit =
                    |row: &register_model::RegisterInstructionConstraint,
                     existing: &[register_model::RegisterUnitId]| {
                        row.clobbers
                            .iter()
                            .any(|u| !existing.contains(u) && live_after.contains(u))
                    };
                let is_protected_foreign = inst
                    .provenance
                    .operations
                    .iter()
                    .any(|op| protected_foreign_ops.binary_search(op).is_ok());
                let is_protected_addr_op = inst
                    .provenance
                    .operations
                    .last()
                    .is_some_and(|op| protected_address_ops.binary_search(op).is_ok());
                let has_fixed_or_tied = inst
                    .operands
                    .iter()
                    .any(|o| o.fixed_view.is_some() || o.tied_to.is_some());

                if !is_protected_foreign
                    && !has_fixed_or_tied
                    && !protected_structural_obs_insts.contains(&inst.id)
                {
                    // 1. FrameAddress(Local(slot), off1) + AddressOffset(off2)
                    //    -> FrameAddress(Local(slot), off1 + off2)
                    if let SelectedInstructionKind::AddressOffset { byte_offset: off2 } = inst.kind
                        && inst.operands.len() == 2
                        && let Some(fa_key) = keys.frame_address
                        && let Some(fa_row) = environment.constraint(fa_key)
                        && !clobbers_live_unit(fa_row, &inst.clobbers)
                    {
                        let ptr = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(local, off1)) = local_frame_addr
                            .get(&ptr)
                            .or_else(|| global_frame_addr.get(&ptr))
                            && let Some(sum) = off1.checked_add(off2)
                            && local_slot_info
                                .get(&local)
                                .is_some_and(|&(sz, _)| sum <= sz)
                        {
                            inst.kind = SelectedInstructionKind::FrameAddress {
                                slot: FrameStorageSlotId::Local(local),
                                byte_offset: sum,
                            };
                            inst.constraint = fa_key;
                            inst.operands = make_operands(fa_row, &[dst]);
                            inst.implicit_uses = fa_row.implicit_uses.clone();
                            inst.implicit_defs = fa_row.implicit_defs.clone();
                            inst.clobbers = fa_row.clobbers.clone();
                            pass_changed = true;
                        }
                    }

                    // 2. AddressOffset(base, off1) + Load*/Store/PackedLoad*/PackedStore*/AddressOffset
                    //    -> direct [base, #off1 + off2]
                    if inst.operands.len() == 2 {
                        let ptr = inst.operands[0].virtual_register;
                        if let Some(&(base, off1)) = local_addr_off
                            .get(&ptr)
                            .or_else(|| global_addr_off.get(&ptr))
                        {
                            let fold_spec = match inst.kind {
                                SelectedInstructionKind::Load8 { byte_offset } => {
                                    Some((byte_offset, 1_u32, false))
                                }
                                SelectedInstructionKind::Load16 { byte_offset } => {
                                    Some((byte_offset, 2, false))
                                }
                                SelectedInstructionKind::Load32 { byte_offset } => {
                                    Some((byte_offset, 4, false))
                                }
                                SelectedInstructionKind::Load64 { byte_offset } => {
                                    Some((byte_offset, 8, false))
                                }
                                SelectedInstructionKind::Store {
                                    byte_offset,
                                    byte_size,
                                } if matches!(byte_size, 1 | 2 | 4 | 8) => {
                                    Some((byte_offset, u32::from(byte_size), false))
                                }
                                SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset }
                                | SelectedInstructionKind::PackedStore32 { byte_offset } => {
                                    Some((byte_offset, 4, true))
                                }
                                SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset }
                                | SelectedInstructionKind::PackedStore64 { byte_offset } => {
                                    Some((byte_offset, 8, true))
                                }
                                SelectedInstructionKind::PackedLoad128 { byte_offset }
                                | SelectedInstructionKind::PackedStore128 { byte_offset } => {
                                    Some((byte_offset, 16, true))
                                }
                                SelectedInstructionKind::AddressOffset { byte_offset } => {
                                    Some((byte_offset, 1, false))
                                }
                                _ => None,
                            };
                            if let Some((off2, scale, allow_unscaled)) = fold_spec
                                && let Some(combined) = off1.checked_add(off2)
                                && offset_admitted(combined, scale, allow_unscaled)
                            {
                                let new_kind = match inst.kind {
                                    SelectedInstructionKind::Load8 { .. } => {
                                        SelectedInstructionKind::Load8 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::Load16 { .. } => {
                                        SelectedInstructionKind::Load16 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::Load32 { .. } => {
                                        SelectedInstructionKind::Load32 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::Load64 { .. } => {
                                        SelectedInstructionKind::Load64 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::Store { byte_size, .. } => {
                                        SelectedInstructionKind::Store {
                                            byte_offset: combined,
                                            byte_size,
                                        }
                                    }
                                    SelectedInstructionKind::PackedLoad32ZeroExtend { .. } => {
                                        SelectedInstructionKind::PackedLoad32ZeroExtend {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedStore32 { .. } => {
                                        SelectedInstructionKind::PackedStore32 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedLoad64ZeroExtend { .. } => {
                                        SelectedInstructionKind::PackedLoad64ZeroExtend {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedStore64 { .. } => {
                                        SelectedInstructionKind::PackedStore64 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedLoad128 { .. } => {
                                        SelectedInstructionKind::PackedLoad128 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::PackedStore128 { .. } => {
                                        SelectedInstructionKind::PackedStore128 {
                                            byte_offset: combined,
                                        }
                                    }
                                    SelectedInstructionKind::AddressOffset { .. } => {
                                        SelectedInstructionKind::AddressOffset {
                                            byte_offset: combined,
                                        }
                                    }
                                    _ => unreachable!(),
                                };
                                inst.kind = new_kind;
                                inst.operands[0].virtual_register = base;
                                pass_changed = true;
                            }
                        }
                    }

                    // 3. FrameAddress(Local(slot), off1) + Load/Store -> direct frame form
                    if inst.operands.len() == 2 {
                        let ptr = inst.operands[0].virtual_register;
                        let val_or_dst = inst.operands[1].virtual_register;
                        if let Some(&(local, off1)) = local_frame_addr
                            .get(&ptr)
                            .or_else(|| global_frame_addr.get(&ptr))
                            && let Some(&(slot_size, slot_align)) = local_slot_info.get(&local)
                        {
                            let slot = FrameStorageSlotId::Local(local);
                            let rewritten_frame = match inst.kind {
                                SelectedInstructionKind::Load8 { byte_offset } => {
                                    off1.checked_add(byte_offset).and_then(|sum| {
                                        (sum.checked_add(1).is_some_and(|e| e <= slot_size))
                                            .then(|| {
                                                keys.load8_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::Load8Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                        false,
                                                    )
                                                })
                                            })
                                            .flatten()
                                    })
                                }
                                SelectedInstructionKind::Load16 { byte_offset } => {
                                    off1.checked_add(byte_offset).and_then(|sum| {
                                        (sum.checked_add(2).is_some_and(|e| e <= slot_size))
                                            .then(|| {
                                                keys.load16_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::Load16Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                        false,
                                                    )
                                                })
                                            })
                                            .flatten()
                                    })
                                }
                                SelectedInstructionKind::Load32 { byte_offset } => {
                                    off1.checked_add(byte_offset).and_then(|sum| {
                                        (sum.checked_add(4).is_some_and(|e| e <= slot_size))
                                            .then(|| {
                                                keys.load32_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::Load32Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                        false,
                                                    )
                                                })
                                            })
                                            .flatten()
                                    })
                                }
                                SelectedInstructionKind::Load64 { byte_offset } => {
                                    off1.checked_add(byte_offset).and_then(|sum| {
                                        (sum.checked_add(8).is_some_and(|e| e <= slot_size))
                                            .then(|| {
                                                keys.load64_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::Load64Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                        false,
                                                    )
                                                })
                                            })
                                            .flatten()
                                    })
                                }
                                SelectedInstructionKind::Store {
                                    byte_offset,
                                    byte_size,
                                } if !(is_protected_addr_op && byte_offset == 0 && off1 == 0) => {
                                    off1.checked_add(byte_offset).and_then(|sum| {
                                    let width = u32::from(byte_size);
                                    if !sum.checked_add(width).is_some_and(|e| e <= slot_size) {
                                        return None;
                                    }
                                    match byte_size {
                                        1 => keys.store8_frame.map(|k| {
                                            (
                                                SelectedInstructionKind::Store8Frame {
                                                    slot,
                                                    byte_offset: sum,
                                                },
                                                k,
                                                true,
                                            )
                                        }),
                                        2 => keys.store16_frame.map(|k| {
                                            (
                                                SelectedInstructionKind::Store16Frame {
                                                    slot,
                                                    byte_offset: sum,
                                                },
                                                k,
                                                true,
                                            )
                                        }),
                                        4 => keys.store32_frame.map(|k| {
                                            (
                                                SelectedInstructionKind::Store32Frame {
                                                    slot,
                                                    byte_offset: sum,
                                                },
                                                k,
                                                true,
                                            )
                                        }),
                                        8 if slot_align >= 8 && sum.is_multiple_of(8) => {
                                            keys.store64.map(|k| {
                                                (
                                                    SelectedInstructionKind::Store64 {
                                                        slot,
                                                        byte_offset: sum,
                                                    },
                                                    k,
                                                    true,
                                                )
                                            })
                                        }
                                        _ => None,
                                    }
                                    })
                                }
                                SelectedInstructionKind::PackedLoad128 { byte_offset } => {
                                    off1.checked_add(byte_offset).and_then(|sum| {
                                        (sum.checked_add(16).is_some_and(|e| e <= slot_size))
                                            .then(|| {
                                                keys.packed_load_128_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::PackedLoad128Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                        true,
                                                    )
                                                })
                                            })
                                            .flatten()
                                    })
                                }
                                SelectedInstructionKind::PackedStore128 { byte_offset } => {
                                    off1.checked_add(byte_offset).and_then(|sum| {
                                        (sum.checked_add(16).is_some_and(|e| e <= slot_size))
                                            .then(|| {
                                                keys.packed_store_128_frame.map(|k| {
                                                    (
                                                        SelectedInstructionKind::PackedStore128Frame {
                                                            slot,
                                                            byte_offset: sum,
                                                        },
                                                        k,
                                                        true,
                                                    )
                                                })
                                            })
                                            .flatten()
                                    })
                                }
                                _ => None,
                            };
                            if let Some((new_kind, new_key, needs_scratch)) = rewritten_frame
                                && let Some(new_row) = environment.constraint(new_key)
                                && !clobbers_live_unit(new_row, &inst.clobbers)
                            {
                                let vregs: Vec<VirtualRegisterId> = if needs_scratch {
                                    let scratch = alloc_scratch(inst.id, 1);
                                    vec![val_or_dst, scratch]
                                } else {
                                    vec![val_or_dst]
                                };
                                inst.kind = new_kind;
                                inst.constraint = new_key;
                                inst.operands = make_operands(new_row, &vregs);
                                inst.implicit_uses = new_row.implicit_uses.clone();
                                inst.implicit_defs = new_row.implicit_defs.clone();
                                inst.clobbers = new_row.clobbers.clone();
                                pass_changed = true;
                            }
                        }
                    }

                    // 4. ShiftLeftI64Immediate(scale) + WrappingAddI64/ByteViewAddress + Load{8,16,32,64} { byte_offset: 0 }
                    //    -> Load{8,16,32,64}Indexed(base, idx, dst)
                    if inst.operands.len() == 2 {
                        let indexed_spec = match inst.kind {
                            SelectedInstructionKind::Load8 { byte_offset: 0 } => Some((
                                0_u8,
                                SelectedInstructionKind::Load8Indexed,
                                keys.load8_indexed,
                            )),
                            SelectedInstructionKind::Load16 { byte_offset: 0 } => Some((
                                1,
                                SelectedInstructionKind::Load16Indexed,
                                keys.scaled_indexed_load,
                            )),
                            SelectedInstructionKind::Load32 { byte_offset: 0 } => Some((
                                2,
                                SelectedInstructionKind::Load32Indexed,
                                keys.scaled_indexed_load,
                            )),
                            SelectedInstructionKind::Load64 { byte_offset: 0 } => Some((
                                3,
                                SelectedInstructionKind::Load64Indexed,
                                keys.scaled_indexed_load,
                            )),
                            _ => None,
                        };
                        if let Some((req_shift, idx_kind, Some(idx_key))) = indexed_spec
                            && let Some(idx_row) = environment.constraint(idx_key)
                            && !clobbers_live_unit(idx_row, &inst.clobbers)
                        {
                            let ptr = inst.operands[0].virtual_register;
                            let dst = inst.operands[1].virtual_register;
                            if let Some(&(a, b)) = local_add_pair
                                .get(&ptr)
                                .or_else(|| global_add_pair.get(&ptr))
                            {
                                let matched = if req_shift == 0 {
                                    Some((a, b))
                                } else if let Some(&(idx, s)) = local_shift_left
                                    .get(&b)
                                    .or_else(|| global_shift_left.get(&b))
                                    && s == req_shift
                                {
                                    Some((a, idx))
                                } else if let Some(&(idx, s)) = local_shift_left
                                    .get(&a)
                                    .or_else(|| global_shift_left.get(&a))
                                    && s == req_shift
                                {
                                    Some((b, idx))
                                } else {
                                    None
                                };
                                if let Some((base, idx)) = matched {
                                    inst.kind = idx_kind;
                                    inst.constraint = idx_key;
                                    inst.operands = make_operands(idx_row, &[base, idx, dst]);
                                    inst.implicit_uses = idx_row.implicit_uses.clone();
                                    inst.implicit_defs = idx_row.implicit_defs.clone();
                                    inst.clobbers = idx_row.clobbers.clone();
                                    pass_changed = true;
                                }
                            }
                        }
                    }
                }

                // Invalidate local maps for any register defined by this instruction.
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        let def = op.virtual_register;
                        local_frame_addr.remove(&def);
                        local_addr_off.retain(|&k, &mut (b, _)| k != def && b != def);
                        local_shift_left.retain(|&k, &mut (s, _)| k != def && s != def);
                        local_add_pair.retain(|&k, &mut (a, b)| k != def && a != def && b != def);
                    }
                }

                // Record new local definitions.
                match inst.kind {
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(local),
                        byte_offset,
                    } if inst.operands.len() == 1 => {
                        local_frame_addr
                            .insert(inst.operands[0].virtual_register, (local, byte_offset));
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if base != dst {
                            local_addr_off.insert(dst, (base, byte_offset));
                        }
                    }
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if inst.operands.len() == 2 && matches!(shift, 1..=3) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if src != dst {
                            local_shift_left.insert(dst, (src, shift));
                        }
                    }
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ByteViewAddress
                        if inst.operands.len() == 3 =>
                    {
                        let a = inst.operands[0].virtual_register;
                        let b = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if a != dst && b != dst {
                            local_add_pair.insert(dst, (a, b));
                        }
                    }
                    _ => {}
                }
            }
        }

        if !pass_changed {
            break;
        }
        changed = true;
    }

    if !new_vregs.is_empty() {
        function.virtual_registers.extend(new_vregs);
    }
    changed
}
