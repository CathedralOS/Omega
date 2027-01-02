// Intra-block scalar constant propagation, bit-width tracking, and immediate-ALU folding.

use super::*;

struct ScalarFoldFacts<'a> {
    consts: &'a mut VregStampMap<u64>,
    clean_bits: &'a mut VregStampMap<u8>,
    masked_mod64: &'a mut VregStampMap<VirtualRegisterId>,
    linear_offset: &'a mut VregStampMap<(VirtualRegisterId, u64)>,
}

impl ScalarFoldFacts<'_> {
    #[inline]
    fn clear_all(&mut self) {
        self.consts.clear();
        self.clean_bits.clear();
        self.masked_mod64.clear();
        self.linear_offset.clear();
    }

    #[inline]
    fn clear_destination(&mut self, destination: VirtualRegisterId) {
        clear_dst_facts(
            destination,
            self.consts,
            self.clean_bits,
            self.masked_mod64,
            self.linear_offset,
        );
    }

    #[inline]
    fn record_constant(&mut self, destination: VirtualRegisterId, value: u64) {
        record_const_and_bits(self.consts, self.clean_bits, destination, value);
    }

    #[inline]
    fn get_const(
        &self,
        register: VirtualRegisterId,
        global_consts: &VregStampMap<u64>,
    ) -> Option<u64> {
        self.consts
            .get(&register)
            .or_else(|| global_consts.get(&register))
            .copied()
    }
}

struct ScalarRowRewriter<'a> {
    const_defs: &'a mut VregStampMap<(usize, usize)>,
    folded_into: &'a mut FirstFoldMap,
    block_index: usize,
    instruction_index: usize,
    rewritten: &'a mut bool,
}

impl ScalarRowRewriter<'_> {
    fn rewrite(
        &mut self,
        inst: &mut walk::ScalarRow<'_>,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        row: &RegisterInstructionConstraint,
        registers: &[VirtualRegisterId],
    ) {
        for operand in inst.operands.iter() {
            if matches!(
                operand.access,
                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
            ) && self.const_defs.contains_key(&operand.virtual_register)
                && !registers.contains(&operand.virtual_register)
            {
                self.folded_into.insert_first(
                    operand.virtual_register,
                    (self.block_index, self.instruction_index),
                );
            }
        }
        inst.kind = kind;
        inst.constraint = Some(key);
        *inst.operands = make_operands(row, registers).into();
        inst.implicit_uses = row.implicit_uses.as_slice().into();
        inst.implicit_defs = row.implicit_defs.as_slice().into();
        inst.clobbers = row.clobbers.as_slice().into();
        *self.rewritten = true;
    }

    #[allow(clippy::too_many_arguments)]
    fn fold_to_constant(
        &mut self,
        inst: &mut walk::ScalarRow<'_>,
        destination: VirtualRegisterId,
        folded_value: u64,
        materialize_key: RegisterConstraintKey,
        materialize_row: &RegisterInstructionConstraint,
        facts: &mut ScalarFoldFacts<'_>,
        is_multi_def: bool,
    ) {
        self.rewrite(
            inst,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(folded_value),
            },
            materialize_key,
            materialize_row,
            &[destination],
        );
        facts.clear_destination(destination);
        if !is_multi_def {
            facts.record_constant(destination, folded_value);
        }
    }

    fn fold_to_copy(
        &mut self,
        inst: &mut walk::ScalarRow<'_>,
        source: VirtualRegisterId,
        destination: VirtualRegisterId,
        copy_key: RegisterConstraintKey,
        copy_row: &RegisterInstructionConstraint,
        facts: &mut ScalarFoldFacts<'_>,
    ) {
        self.rewrite(
            inst,
            SelectedInstructionKind::CopyI64,
            copy_key,
            copy_row,
            &[source, destination],
        );
        facts.clear_destination(destination);
    }
}

#[inline]
fn eval_unary_immediate(kind: SelectedInstructionKind, constant: u64) -> Option<u64> {
    if let SelectedInstructionKind::AddressOffset { byte_offset } = kind {
        Some(constant.wrapping_add(u64::from(byte_offset)))
    } else if let SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } = kind {
        integer_value_to_u64(immediate.into_integer_value())
            .map(|immediate_value| constant.wrapping_add(immediate_value))
    } else if let SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. } = kind {
        integer_value_to_u64(immediate.into_integer_value())
            .map(|immediate_value| constant.wrapping_sub(immediate_value))
    } else if let SelectedInstructionKind::ShiftLeftI64Immediate { shift } = kind
        && (1..=63).contains(&shift)
    {
        Some(constant.wrapping_shl(u32::from(shift)))
    } else if let SelectedInstructionKind::ShiftRightU64Immediate { shift } = kind
        && (1..=63).contains(&shift)
    {
        Some(constant.wrapping_shr(u32::from(shift)))
    } else if let SelectedInstructionKind::ShiftRightI64Immediate { shift } = kind
        && (1..=63).contains(&shift)
    {
        Some(((constant as i64).wrapping_shr(u32::from(shift))) as u64)
    } else if let SelectedInstructionKind::RotateRightI64Immediate { shift } = kind
        && (1..=63).contains(&shift)
    {
        Some(constant.rotate_right(u32::from(shift)))
    } else if let SelectedInstructionKind::RotateRightI32Immediate { shift } = kind
        && (1..=31).contains(&shift)
    {
        Some(u64::from((constant as u32).rotate_right(u32::from(shift))))
    } else if let SelectedInstructionKind::WrappingAddI64Immediate { offset } = kind {
        Some(constant.wrapping_add(i64::from(offset) as u64))
    } else if let SelectedInstructionKind::BitwiseAndI64Immediate { mask } = kind {
        Some(constant & mask)
    } else if let SelectedInstructionKind::BitwiseOrI64Immediate { mask } = kind {
        Some(constant | mask)
    } else if let SelectedInstructionKind::BitwiseXorI64Immediate { mask } = kind {
        Some(constant ^ mask)
    } else if let SelectedInstructionKind::ExtractBitsU64 { shift, width } = kind
        && shift >= 1
        && width >= 1
        && u16::from(shift) + u16::from(width) <= 64
    {
        let shifted = constant >> shift;
        Some(if width == 64 {
            shifted
        } else {
            shifted & ((1u64 << width) - 1)
        })
    } else {
        None
    }
}

#[inline]
fn immediate_shift_kind(
    kind: SelectedInstructionKind,
    shift: u8,
) -> Option<SelectedInstructionKind> {
    if matches!(
        kind,
        SelectedInstructionKind::WrappingShiftLeftI64
            | SelectedInstructionKind::ExactShiftLeftI64 { .. }
    ) {
        Some(SelectedInstructionKind::ShiftLeftI64Immediate { shift })
    } else if matches!(
        kind,
        SelectedInstructionKind::WrappingShiftRightU64
            | SelectedInstructionKind::ExactShiftRightU64 { .. }
    ) {
        Some(SelectedInstructionKind::ShiftRightU64Immediate { shift })
    } else if matches!(
        kind,
        SelectedInstructionKind::WrappingShiftRightI64
            | SelectedInstructionKind::ExactShiftRightI64 { .. }
    ) {
        Some(SelectedInstructionKind::ShiftRightI64Immediate { shift })
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
fn try_fold_const_shift(
    inst: &mut walk::ScalarRow<'_>,
    facts: &mut ScalarFoldFacts<'_>,
    global_consts: &VregStampMap<u64>,
    keys: &SelectedConstraintKeys,
    copy_row: Option<&RegisterInstructionConstraint>,
    extend_row: Option<&RegisterInstructionConstraint>,
    is_multi_def_destination: bool,
    can_rewrite: &impl Fn(&RegisterInstructionConstraint, usize, &walk::ScalarRow<'_>) -> bool,
    rewriter: &mut ScalarRowRewriter<'_>,
) -> bool {
    let left_register = inst.operands[0].virtual_register;
    let right_register = inst.operands[1].virtual_register;
    let destination = inst.operands[2].virtual_register;
    let Some(constant) = facts.get_const(right_register, global_consts) else {
        return false;
    };
    if constant == 0 {
        if let Some(row) = copy_row
            && can_rewrite(row, 2, inst)
        {
            rewriter.fold_to_copy(inst, left_register, destination, keys.copy_i64, row, facts);
            return true;
        }
    } else if (1..=63).contains(&constant)
        && let Some(row) = extend_row
        && can_rewrite(row, 2, inst)
        && let Some(new_kind) = immediate_shift_kind(inst.kind, constant as u8)
    {
        let is_unsigned_shift_right = matches!(
            new_kind,
            SelectedInstructionKind::ShiftRightU64Immediate { .. }
        );
        rewriter.rewrite(
            inst,
            new_kind,
            keys.extend_integer_word,
            row,
            &[left_register, destination],
        );
        facts.clear_destination(destination);
        if is_unsigned_shift_right && !is_multi_def_destination {
            facts
                .clean_bits
                .insert(destination, 64u8.saturating_sub(constant as u8));
        }
        return true;
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn select_compare_immediate<'a>(
    constant: u64,
    environment: &ValidatedTargetRegisterEnvironment,
    is_x86_64: bool,
    keys: &SelectedConstraintKeys,
    compare_zero_row: Option<&'a RegisterInstructionConstraint>,
    compare_immediate_row: Option<&'a RegisterInstructionConstraint>,
    inst: &walk::ScalarRow<'_>,
    can_rewrite: &impl Fn(&RegisterInstructionConstraint, usize, &walk::ScalarRow<'_>) -> bool,
) -> Option<(
    SelectedInstructionKind,
    RegisterConstraintKey,
    &'a RegisterInstructionConstraint,
)> {
    if constant == 0
        && let Some(row) = compare_zero_row
        && can_rewrite(row, 1, inst)
    {
        Some((
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            row,
        ))
    } else if environment.admits_scalar_unsigned_immediate(constant)
        && let Some(row) = compare_immediate_row
        && can_rewrite(row, 1, inst)
    {
        Some((
            SelectedInstructionKind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::unsigned(constant),
            },
            keys.compare_i64_immediate,
            row,
        ))
    } else if is_x86_64
        && let Ok(signed_immediate) = i32::try_from(constant as i64)
        && let Some(row) = compare_immediate_row
        && can_rewrite(row, 1, inst)
    {
        let immediate = if signed_immediate >= 0 {
            IntegerValue::Unsigned(u128::from(signed_immediate as u64))
        } else {
            IntegerValue::Signed(i128::from(signed_immediate))
        };
        Some((
            SelectedInstructionKind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    immediate,
                )
                .expect("selected immediate fits 64 bits"),
            },
            keys.compare_i64_immediate,
            row,
        ))
    } else {
        None
    }
}

#[inline]
fn kind_may_affect_slot_analysis(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::AddressOffset { .. }
            | SelectedInstructionKind::FrameAddress { .. }
            | SelectedInstructionKind::ByteViewAddress
            | SelectedInstructionKind::MaterializeI64 { .. }
    ) || kind.memory_effect() != selected_instructions::MemoryEffect::None
}

pub(super) fn fold_rows(
    mut rows: walk::SlabRows<'_>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    non_escaping: impl Fn(LocalStorageSlotId) -> bool,
    scratch: &mut ScalarImmScratch,
) -> ScalarWalkOutcome {
    let multi_def_vregs = MultiDefLookup(is_multi_def);
    let materialize_row = environment.constraint(keys.materialize_i64);
    let copy_row = environment.constraint(keys.copy_i64);
    let extend_row = environment.constraint(keys.extend_integer_word);
    let address_offset_key = keys.address_offset;
    let address_offset_row = address_offset_key.and_then(|key| environment.constraint(key));
    let add_imm_row = environment.constraint(keys.add_i64_immediate);
    let sub_imm_row = environment.constraint(keys.subtract_i64_immediate);
    let compare_zero_row = environment.constraint(keys.compare_i64_zero);
    let compare_immediate_row = environment.constraint(keys.compare_i64_immediate);
    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);
    let architecture = environment.physical().model().architecture;
    let is_x86_64 = architecture == target::Architecture::X86_64;
    let is_aarch64 = architecture == target::Architecture::Aarch64;
    let can_encode_logical_imm = |mask: u64| -> bool {
        (is_x86_64 && i32::try_from(mask as i64).is_ok())
            || (is_aarch64
                && selected_instructions::instructions::aarch64_logical_immediate_encoding(mask)
                    .is_some())
    };

    let has_mem_accesses = !rows.contracts().memory_accesses.is_empty();
    let mem_access_insts = &mut scratch.mem_access_insts;
    mem_access_insts.clear();
    for access in &rows.contracts().memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let can_rewrite = |row: &RegisterInstructionConstraint,
                       expected_len: usize,
                       existing: &walk::ScalarRow<'_>|
     -> bool {
        (!has_mem_accesses || !mem_access_insts.contains(existing.id.0))
            && row.operands.len() == expected_len
            && row
                .operands
                .iter()
                .all(|operand| operand.tied_to.is_none() && operand.fixed_view.is_none())
            && row_effects_fit(row, existing)
    };
    // The caller counts entry definitions, edge parameters and UseDef
    // operands in the same multi-definition set used by DCE.
    let global_consts = &mut scratch.global_consts;
    global_consts.clear();
    let global_masked_mod64 = &mut scratch.global_masked_mod64;
    global_masked_mod64.clear();
    let mask6_defs = &mut scratch.mask6_defs;
    mask6_defs.clear();
    let const_defs = &mut scratch.const_defs;
    const_defs.clear();
    let folded_into = &mut scratch.folded_into;
    folded_into.clear();
    let folded_mask6_into = &mut scratch.folded_mask6_into;
    folded_mask6_into.clear();

    let mut consts = std::mem::replace(&mut scratch.consts, VregStampMap::new());
    let mut clean_bits = std::mem::replace(&mut scratch.clean_bits, VregStampMap::new());
    let mut masked_mod64 = std::mem::replace(&mut scratch.masked_mod64, VregStampMap::new());
    let mut linear_offset = std::mem::replace(&mut scratch.linear_offset, VregStampMap::new());
    let mut facts = ScalarFoldFacts {
        consts: &mut consts,
        clean_bits: &mut clean_bits,
        masked_mod64: &mut masked_mod64,
        linear_offset: &mut linear_offset,
    };
    let mut numbers = Numbers::new(scratch.numbers.retained(), &mut scratch.epoch);

    let use_count = &mut scratch.use_count;
    use_count.clear();
    let deferred_const_compares = scratch.deferred_const_compares.reset();
    let cross_block_copy_dsts = &mut scratch.cross_block_copy_dsts;
    cross_block_copy_dsts.clear();
    let slot_values = &mut scratch.slot_values;
    let mut outcome = ScalarWalkOutcome::default();
    let mut has_materialize_i64 = false;
    let order = scratch.order.compute(&rows);
    for &block_index in order {
        facts.clear_all();
        numbers.clear();
        slot_values.clear();
        let mut pending_commuted_compare: Option<(
            usize,
            VirtualRegisterId,
            VirtualRegisterId,
            SelectedInstructionKind,
            RegisterConstraintKey,
            &RegisterInstructionConstraint,
        )> = None;
        let mut saw_shl = false;
        let mut saw_shr = false;
        let mut saw_split_store = false;
        let mut saw_forward_load = false;
        let (contracts, block) = rows.split_block_mut(block_index);
        let edge_transfer = matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. });
        for (instruction_index, output) in block.instructions.iter_mut().enumerate() {
            let old_kind = output.kind;
            let mut row = walk::ScalarRow {
                id: output.id,
                kind: output.kind,
                constraint: None,
                operands: &mut output.operands,
                implicit_uses: output.implicit_uses,
                implicit_defs: output.implicit_defs,
                clobbers: output.clobbers,
                provenance: &output.provenance,
            };
            let mut rewritten_flag = false;
            {
                let inst = &mut row;
                let rewritten = &mut rewritten_flag;
                (|| {
                    if pending_commuted_compare.is_some()
                        && (inst.kind.effect().touches_flags
                            || !inst.implicit_uses.is_empty()
                            || !inst.implicit_defs.is_empty()
                            || !inst.clobbers.is_empty())
                    {
                        pending_commuted_compare = None;
                    }
                    let has_fixed_or_tied = inst.operands.iter().any(|operand| {
                        operand.fixed_view.is_some()
                            || operand.tied_to.is_some()
                            || (operand.access != RegisterOperandAccess::Def
                                && operand.early_clobber)
                    });
                    // Propagate the stored value's facts, leaving the read and its
                    // evidence for reverse cleanup. Forget slots at any possible
                    // aliasing effect. A narrower or overlapping store kills the fact.
                    let plain = |register: VirtualRegisterId| {
                        contracts
                            .virtual_registers
                            .get(register.0 as usize)
                            .is_some_and(|row| {
                                row.id == register
                                    && row.entry_fixed_view.is_none()
                                    && matches!(
                                        row.origin,
                                        VirtualRegisterOrigin::InstructionResult { .. }
                                            | VirtualRegisterOrigin::EntryParameter { .. }
                                    )
                            })
                            && !multi_def_vregs.contains(&register)
                    };
                    if !contracts.local_storage_slots.is_empty() {
                        if edge_transfer
                            || !cleanup::is_pure_provenance(inst.provenance)
                            || mem_access_insts.contains(inst.id.0)
                            || inst.operands.iter().any(|operand| {
                                contracts
                                    .virtual_registers
                                    .get(operand.virtual_register.0 as usize)
                                    .is_some_and(|register| {
                                        matches!(
                                            register.origin,
                                            VirtualRegisterOrigin::StructuralObservation { .. }
                                        )
                                    })
                            })
                        {
                            slot_values.clear();
                        } else if let SelectedInstructionKind::Store64 { slot, byte_offset } =
                            inst.kind
                            && let FrameStorageSlotId::Local(local) = slot.expand()
                            && non_escaping(local)
                            && let [source, scratch_defs @ ..] = inst.operands.as_slice()
                            && source.access == RegisterOperandAccess::Use
                            && source.fixed_view.is_none()
                            && source.tied_to.is_none()
                            && !source.early_clobber
                            && scratch_defs
                                .iter()
                                .all(|operand| operand.access == RegisterOperandAccess::Def)
                            && plain(source.virtual_register)
                        {
                            slot_values
                                .insert(slot.expand(), (byte_offset, source.virtual_register));
                        } else if let SelectedInstructionKind::Load64Frame { slot, byte_offset } =
                            inst.kind
                            && let [destination] = inst.operands.as_slice()
                            && destination.access == RegisterOperandAccess::Def
                            && !has_fixed_or_tied
                            && plain(destination.virtual_register)
                            && let Some(&(offset, source)) = slot_values.get(&slot.expand())
                            && offset == byte_offset
                            && contracts.virtual_registers[source.0 as usize].class
                                == destination.class
                            && let Some(constant) = facts.get_const(source, global_consts)
                        {
                            facts.record_constant(destination.virtual_register, constant);
                            numbers.clear();
                            return;
                        } else if inst.kind.is_call_or_barrier()
                            || inst.kind.memory_effect()
                                != selected_instructions::MemoryEffect::None
                        {
                            slot_values.clear();
                        }
                    }
                    // Fold the displacement as soon as both definitions are known.
                    // Structural observations and ABI transports never enter plain().
                    if !has_fixed_or_tied
                        && contracts.normalized_foreign_calls.is_empty()
                        && let [pointer, value] = inst.operands.as_slice()
                        && pointer.access == RegisterOperandAccess::Use
                        && plain(pointer.virtual_register)
                        && plain(value.virtual_register)
                        && matches!(
                            inst.kind,
                            SelectedInstructionKind::Load8 { .. }
                                | SelectedInstructionKind::Load16 { .. }
                                | SelectedInstructionKind::Load32 { .. }
                                | SelectedInstructionKind::Load64 { .. }
                                | SelectedInstructionKind::Store { .. }
                        )
                        && let Some(&(base, displacement)) =
                            facts.linear_offset.get(&pointer.virtual_register)
                        && plain(base)
                        && contracts.virtual_registers[base.0 as usize].class == pointer.class
                        && let Ok(offset) = u32::try_from(displacement)
                        && let Ok(kind) = crate::selected_rewrites::address_and_load_rewrites::address_fold::admission::fold_displacement(
                            inst.kind,
                            offset,
                            architecture,
                            true,
                        )
                    {
                        inst.kind = kind;
                        inst.operands[0].virtual_register = base;
                        *rewritten = true;
                    }
                    let mut rewriter = ScalarRowRewriter {
                        const_defs,
                        folded_into,
                        block_index,
                        instruction_index,
                        rewritten,
                    };
                    // Number only untied, total GPR expressions. Keep the result ID
                    // and provenance here. Reverse cleanup owns any eventual deletion.
                    if inst.kind.is_call_or_barrier()
                        || inst.kind.effect().may_trap
                        || inst.provenance.has_any_obligations()
                        || !inst.implicit_defs.is_empty()
                        || !inst.implicit_uses.is_empty()
                        || !inst.clobbers.is_empty()
                        || mem_access_insts.contains(inst.id.0)
                    {
                        numbers.clear();
                    } else if !has_fixed_or_tied
                        && contracts.boundary_settlements.is_empty()
                        && contracts.normalized_foreign_calls.is_empty()
                        && cleanup::is_pure_provenance(inst.provenance)
                        && let Some(key) = Key::scalar(inst.kind, inst.operands.as_slice())
                        && let Some(destination) = inst.operands.last()
                        && inst
                            .operands
                            .iter()
                            .all(|operand| !multi_def_vregs.contains(&operand.virtual_register))
                        && let Some(row) = copy_row
                        && can_rewrite(row, 2, inst)
                        && row
                            .operands
                            .iter()
                            .all(|operand| operand.class == destination.class)
                    {
                        let destination = destination.virtual_register;
                        let result = |id: VirtualRegisterId| {
                            contracts
                                .virtual_registers
                                .get(id.0 as usize)
                                .filter(|register| {
                                    register.id == id
                                        && register.entry_fixed_view.is_none()
                                        && matches!(
                                            register.origin,
                                            VirtualRegisterOrigin::InstructionResult { .. }
                                        )
                                })
                        };
                        if let Some(current) = result(destination) {
                            if let Some(previous) = numbers.get(key)
                                && instruction_index - previous.position <= 32
                                && let Some(source) = result(previous.register)
                                && source.scalar_type == current.scalar_type
                                && source.class == current.class
                            {
                                rewriter.rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[source.id, destination],
                                );
                            } else {
                                numbers.record(key, destination, instruction_index);
                            }
                        }
                    }
                    let is_fixed_count_shift = matches!(
                        inst.kind,
                        SelectedInstructionKind::WrappingShiftLeftI64
                            | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                            | SelectedInstructionKind::WrappingShiftRightU64
                            | SelectedInstructionKind::ExactShiftRightU64 { .. }
                            | SelectedInstructionKind::WrappingShiftRightI64
                            | SelectedInstructionKind::ExactShiftRightI64 { .. }
                    ) && inst.operands.len() == 3
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Use
                        && inst.operands[2].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[2].fixed_view.is_none()
                        && inst
                            .operands
                            .iter()
                            .all(|operand| operand.tied_to.is_none())
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber;
                    if !has_fixed_or_tied {
                        // Targeted immediate-folding peephole match; unmatched instructions are left unchanged.
                        match inst.kind {
                            SelectedInstructionKind::MaterializeI64 { value }
                                if inst.operands.len() == 1 =>
                            {
                                let destination = inst.operands[0].virtual_register;
                                if !multi_def_vregs.contains(&destination)
                                    && inst.provenance.edges_slice().is_empty()
                                    && !inst.provenance.has_any_obligations()
                                {
                                    rewriter
                                        .const_defs
                                        .insert(destination, (block_index, instruction_index));
                                }
                                facts.clear_destination(destination);
                                if inst.operands[0].access == RegisterOperandAccess::Def
                                    && let Some(constant) =
                                        integer_value_to_u64(value.into_integer_value())
                                {
                                    // The latest definition is known here, but only a
                                    // unique definition is valid in another block.
                                    if !multi_def_vregs.contains(&destination) {
                                        global_consts.insert(destination, constant);
                                    }
                                    facts.record_constant(destination, constant);
                                }
                                return;
                            }
                            SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                                let source = inst.operands[0].virtual_register;
                                let destination = inst.operands[1].virtual_register;
                                let source_const = facts.get_const(source, global_consts);
                                let source_bits = facts.clean_bits.get(&source).copied();
                                let source_linear_offset =
                                    facts.linear_offset.get(&source).copied();
                                let source_masked_mod64 = facts.masked_mod64.get(&source).copied();
                                facts.clear_destination(destination);
                                if !multi_def_vregs.contains(&destination) {
                                    if let Some(constant) = source_const {
                                        facts.consts.insert(destination, constant);
                                    }
                                    if let Some(bits) = source_bits {
                                        facts.clean_bits.insert(destination, bits);
                                    }
                                    if let Some(offset) = source_linear_offset {
                                        facts.linear_offset.insert(destination, offset);
                                    }
                                    if let Some(unmasked) = source_masked_mod64 {
                                        facts.masked_mod64.insert(destination, unmasked);
                                    }
                                }
                                return;
                            }
                            SelectedInstructionKind::AddressOffset { .. }
                            | SelectedInstructionKind::ExactAddI64Immediate { .. }
                            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
                            | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
                            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
                            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
                            | SelectedInstructionKind::RotateRightI64Immediate { .. }
                            | SelectedInstructionKind::RotateRightI32Immediate { .. }
                            | SelectedInstructionKind::WrappingAddI64Immediate { .. }
                            | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
                            | SelectedInstructionKind::BitwiseOrI64Immediate { .. }
                            | SelectedInstructionKind::BitwiseXorI64Immediate { .. }
                            | SelectedInstructionKind::ExtractBitsU64 { .. }
                                if inst.operands.len() == 2 =>
                            {
                                let source = inst.operands[0].virtual_register;
                                let destination = inst.operands[1].virtual_register;
                                let source_const = facts.get_const(source, global_consts);
                                let source_bits = facts.clean_bits.get(&source).copied();
                                let source_linear_offset =
                                    facts.linear_offset.get(&source).copied();
                                let destination_multi_def = multi_def_vregs.contains(&destination);
                                if let Some(constant) = source_const
                                    && let Some(folded_value) =
                                        eval_unary_immediate(inst.kind, constant)
                                    && let Some(row) = materialize_row
                                    && can_rewrite(row, 1, inst)
                                {
                                    rewriter.fold_to_constant(
                                        inst,
                                        destination,
                                        folded_value,
                                        keys.materialize_i64,
                                        row,
                                        &mut facts,
                                        destination_multi_def,
                                    );
                                    return;
                                }
                                facts.clear_destination(destination);
                                if !destination_multi_def {
                                    if let SelectedInstructionKind::AddressOffset { byte_offset } =
                                        inst.kind
                                        && !multi_def_vregs.contains(&source)
                                    {
                                        let (root, base_offset) =
                                            source_linear_offset.unwrap_or((source, 0));
                                        if let Some(total) =
                                            base_offset.checked_add(u64::from(byte_offset))
                                        {
                                            facts.linear_offset.insert(destination, (root, total));
                                        }
                                    } else if let SelectedInstructionKind::ExactAddI64Immediate {
                                        immediate,
                                        ..
                                    } = inst.kind
                                        && !multi_def_vregs.contains(&source)
                                        && let Some(immediate_value) =
                                            integer_value_to_u64(immediate.into_integer_value())
                                    {
                                        let (root, base_offset) =
                                            source_linear_offset.unwrap_or((source, 0));
                                        if let Some(total) =
                                            base_offset.checked_add(immediate_value)
                                        {
                                            facts.linear_offset.insert(destination, (root, total));
                                        }
                                    } else if let SelectedInstructionKind::ShiftRightU64Immediate {
                                        shift,
                                    } = inst.kind
                                        && (1..=63).contains(&shift)
                                    {
                                        let remaining_bits = 64u8.saturating_sub(shift);
                                        let out_bits = source_bits
                                            .unwrap_or(64)
                                            .saturating_sub(shift)
                                            .min(remaining_bits);
                                        facts.clean_bits.insert(destination, out_bits);
                                    } else if let SelectedInstructionKind::RotateRightI32Immediate {
                                        shift,
                                    } = inst.kind
                                        && (1..=31).contains(&shift)
                                    {
                                        facts.clean_bits.insert(destination, 32);
                                    } else if let SelectedInstructionKind::BitwiseAndI64Immediate {
                                        mask,
                                    } = inst.kind
                                    {
                                        facts
                                            .clean_bits
                                            .insert(destination, (64 - mask.leading_zeros()) as u8);
                                    } else if let SelectedInstructionKind::ExtractBitsU64 {
                                        shift,
                                        width,
                                    } = inst.kind
                                        && shift >= 1
                                        && width >= 1
                                        && u16::from(shift) + u16::from(width) <= 64
                                    {
                                        facts.clean_bits.insert(destination, width);
                                    }
                                }
                                return;
                            }
                            SelectedInstructionKind::BitwiseAndI64Mask { width }
                                if inst.operands.len() == 2 && (1..=63).contains(&width) =>
                            {
                                let source = inst.operands[0].virtual_register;
                                let destination = inst.operands[1].virtual_register;
                                let mask = (1u64 << width) - 1;
                                if let (Some(&constant), Some(row)) =
                                    (facts.consts.get(&source), materialize_row)
                                    && can_rewrite(row, 1, inst)
                                {
                                    rewriter.fold_to_constant(
                                        inst,
                                        destination,
                                        constant & mask,
                                        keys.materialize_i64,
                                        row,
                                        &mut facts,
                                        multi_def_vregs.contains(&destination),
                                    );
                                    return;
                                }
                                let mut kept_mask6 = false;
                                if is_clean_within(facts.clean_bits, source, width)
                                    && let Some(row) = copy_row
                                    && can_rewrite(row, 2, inst)
                                {
                                    rewriter.rewrite(
                                        inst,
                                        SelectedInstructionKind::CopyI64,
                                        keys.copy_i64,
                                        row,
                                        &[source, destination],
                                    );
                                } else if matches!(width, 8 | 16 | 32)
                                    && let Some(row) = copy_row
                                    && can_rewrite(row, 2, inst)
                                {
                                    let zext = match width {
                                        8 => SelectedInstructionKind::ZeroExtendU8,
                                        16 => SelectedInstructionKind::ZeroExtendU16,
                                        _ => SelectedInstructionKind::ZeroExtendU32,
                                    };
                                    rewriter.rewrite(
                                        inst,
                                        zext,
                                        keys.copy_i64,
                                        row,
                                        &[source, destination],
                                    );
                                } else if width == 6 {
                                    kept_mask6 = true;
                                }
                                let out_bits = facts
                                    .clean_bits
                                    .get(&source)
                                    .copied()
                                    .unwrap_or(64)
                                    .min(width);
                                facts.clear_destination(destination);
                                if !multi_def_vregs.contains(&destination) {
                                    facts.clean_bits.insert(destination, out_bits);
                                    if kept_mask6 && !multi_def_vregs.contains(&source) {
                                        facts.masked_mod64.insert(destination, source);
                                        global_masked_mod64.insert(destination, source);
                                        if inst.provenance.edges_slice().is_empty()
                                            && !inst.provenance.has_any_obligations()
                                        {
                                            mask6_defs.insert(
                                                destination,
                                                (block_index, instruction_index),
                                            );
                                        }
                                    }
                                }
                                return;
                            }
                            SelectedInstructionKind::Load8 { .. }
                            | SelectedInstructionKind::Load8Frame { .. }
                            | SelectedInstructionKind::Load8Indexed
                            | SelectedInstructionKind::Load16 { .. }
                            | SelectedInstructionKind::Load16Frame { .. }
                            | SelectedInstructionKind::Load16Indexed
                            | SelectedInstructionKind::Load32 { .. }
                            | SelectedInstructionKind::Load32Frame { .. }
                            | SelectedInstructionKind::Load32Indexed => {
                                let bit_width = if matches!(
                                    inst.kind,
                                    SelectedInstructionKind::Load8 { .. }
                                        | SelectedInstructionKind::Load8Frame { .. }
                                        | SelectedInstructionKind::Load8Indexed
                                ) {
                                    8
                                } else if matches!(
                                    inst.kind,
                                    SelectedInstructionKind::Load16 { .. }
                                        | SelectedInstructionKind::Load16Frame { .. }
                                        | SelectedInstructionKind::Load16Indexed
                                ) {
                                    16
                                } else {
                                    32
                                };
                                if let Some(destination_operand) = inst
                                    .operands
                                    .iter()
                                    .find(|operand| operand.access == RegisterOperandAccess::Def)
                                {
                                    let destination = destination_operand.virtual_register;
                                    facts.clear_destination(destination);
                                    if !multi_def_vregs.contains(&destination) {
                                        facts.clean_bits.insert(destination, bit_width);
                                    }
                                }
                                return;
                            }
                            SelectedInstructionKind::ZeroExtendU8
                            | SelectedInstructionKind::ZeroExtendU16
                            | SelectedInstructionKind::ZeroExtendU32
                                if inst.operands.len() == 2 =>
                            {
                                let bit_width: u8 =
                                    if matches!(inst.kind, SelectedInstructionKind::ZeroExtendU8) {
                                        8
                                    } else if matches!(
                                        inst.kind,
                                        SelectedInstructionKind::ZeroExtendU16
                                    ) {
                                        16
                                    } else {
                                        32
                                    };
                                let mask = (1u64 << bit_width) - 1;
                                let source = inst.operands[0].virtual_register;
                                let destination = inst.operands[1].virtual_register;
                                if let (Some(&constant), Some(row)) =
                                    (facts.consts.get(&source), materialize_row)
                                    && can_rewrite(row, 1, inst)
                                {
                                    rewriter.fold_to_constant(
                                        inst,
                                        destination,
                                        constant & mask,
                                        keys.materialize_i64,
                                        row,
                                        &mut facts,
                                        multi_def_vregs.contains(&destination),
                                    );
                                    return;
                                }
                                if is_clean_within(facts.clean_bits, source, bit_width)
                                    && let Some(row) = copy_row
                                    && can_rewrite(row, 2, inst)
                                {
                                    rewriter.rewrite(
                                        inst,
                                        SelectedInstructionKind::CopyI64,
                                        keys.copy_i64,
                                        row,
                                        &[source, destination],
                                    );
                                }
                                let out_bits = facts
                                    .clean_bits
                                    .get(&source)
                                    .copied()
                                    .unwrap_or(bit_width)
                                    .min(bit_width);
                                facts.clear_destination(destination);
                                if !multi_def_vregs.contains(&destination) {
                                    facts.clean_bits.insert(destination, out_bits);
                                }
                                return;
                            }
                            SelectedInstructionKind::BitwiseAndI64Mask { width }
                                if inst.operands.len() == 2 =>
                            {
                                let source = inst.operands[0].virtual_register;
                                let destination = inst.operands[1].virtual_register;
                                facts.clear_destination(destination);
                                if !multi_def_vregs.contains(&destination) {
                                    if width <= 32 {
                                        facts.clean_bits.insert(destination, width);
                                    }
                                    if width == 6 && !multi_def_vregs.contains(&source) {
                                        facts.masked_mod64.insert(destination, source);
                                        if inst.provenance.edges_slice().is_empty()
                                            && !inst.provenance.has_any_obligations()
                                        {
                                            mask6_defs.insert(
                                                destination,
                                                (block_index, instruction_index),
                                            );
                                        }
                                    }
                                }
                                return;
                            }
                            SelectedInstructionKind::BitwiseAndI64 if inst.operands.len() == 3 => {
                                let left_register = inst.operands[0].virtual_register;
                                let right_register = inst.operands[1].virtual_register;
                                let destination = inst.operands[2].virtual_register;
                                if let (Some(left_const), Some(right_const), Some(row)) = (
                                    facts.get_const(left_register, global_consts),
                                    facts.get_const(right_register, global_consts),
                                    materialize_row,
                                ) && can_rewrite(row, 1, inst)
                                {
                                    rewriter.fold_to_constant(
                                        inst,
                                        destination,
                                        left_const & right_const,
                                        keys.materialize_i64,
                                        row,
                                        &mut facts,
                                        multi_def_vregs.contains(&destination),
                                    );
                                    return;
                                }
                                if left_register == right_register
                                    && let Some(row) = copy_row
                                    && can_rewrite(row, 2, inst)
                                {
                                    rewriter.fold_to_copy(
                                        inst,
                                        left_register,
                                        destination,
                                        keys.copy_i64,
                                        row,
                                        &mut facts,
                                    );
                                    return;
                                }
                                let pair = facts
                                    .get_const(right_register, global_consts)
                                    .map(|constant| (left_register, constant))
                                    .or_else(|| {
                                        facts
                                            .get_const(left_register, global_consts)
                                            .map(|constant| (right_register, constant))
                                    });
                                let mut new_mask6_base = None;
                                if let Some((base, constant)) = pair
                                    && let Some(row) = copy_row
                                    && can_rewrite(row, 2, inst)
                                {
                                    if constant == 0
                                        && let Some(row) = materialize_row
                                        && can_rewrite(row, 1, inst)
                                    {
                                        rewriter.fold_to_constant(
                                            inst,
                                            destination,
                                            0,
                                            keys.materialize_i64,
                                            row,
                                            &mut facts,
                                            multi_def_vregs.contains(&destination),
                                        );
                                        return;
                                    } else if constant == u64::MAX
                                        || (constant > 0
                                            && constant < u64::MAX
                                            && (constant & (constant + 1)) == 0
                                            && is_clean_within(
                                                facts.clean_bits,
                                                base,
                                                (constant + 1).trailing_zeros() as u8,
                                            ))
                                    {
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::CopyI64,
                                            keys.copy_i64,
                                            row,
                                            &[base, destination],
                                        );
                                    } else if constant == 0xff {
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::ZeroExtendU8,
                                            keys.copy_i64,
                                            row,
                                            &[base, destination],
                                        );
                                    } else if constant == 0xffff {
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::ZeroExtendU16,
                                            keys.copy_i64,
                                            row,
                                            &[base, destination],
                                        );
                                    } else if constant == 0xffff_ffff {
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::ZeroExtendU32,
                                            keys.copy_i64,
                                            row,
                                            &[base, destination],
                                        );
                                    } else if (1..=0x7fff_ffff).contains(&constant)
                                        && (constant & (constant + 1)) == 0
                                        && let Some(row) = extend_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        let width = (constant + 1).trailing_zeros() as u8;
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::BitwiseAndI64Mask { width },
                                            keys.extend_integer_word,
                                            row,
                                            &[base, destination],
                                        );
                                        if width == 6
                                            && !multi_def_vregs.contains(&destination)
                                            && !multi_def_vregs.contains(&base)
                                        {
                                            new_mask6_base = Some(base);
                                        }
                                    } else if can_encode_logical_imm(constant)
                                        && let Some(row) = extend_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::BitwiseAndI64Immediate {
                                                mask: constant,
                                            },
                                            keys.extend_integer_word,
                                            row,
                                            &[base, destination],
                                        );
                                    }
                                }
                                facts.clear_destination(destination);
                                if let Some(base) = new_mask6_base {
                                    facts.masked_mod64.insert(destination, base);
                                    if inst.provenance.edges_slice().is_empty()
                                        && !inst.provenance.has_any_obligations()
                                    {
                                        mask6_defs
                                            .insert(destination, (block_index, instruction_index));
                                    }
                                }
                                if !multi_def_vregs.contains(&destination)
                                    && let Some((_, constant)) = pair
                                {
                                    facts
                                        .clean_bits
                                        .insert(destination, (64 - constant.leading_zeros()) as u8);
                                }
                                return;
                            }
                            SelectedInstructionKind::BitwiseXorI64 if inst.operands.len() == 3 => {
                                let left_register = inst.operands[0].virtual_register;
                                let right_register = inst.operands[1].virtual_register;
                                let destination = inst.operands[2].virtual_register;
                                if left_register == right_register
                                    && let Some(row) = materialize_row
                                    && can_rewrite(row, 1, inst)
                                {
                                    rewriter.fold_to_constant(
                                        inst,
                                        destination,
                                        0,
                                        keys.materialize_i64,
                                        row,
                                        &mut facts,
                                        multi_def_vregs.contains(&destination),
                                    );
                                    return;
                                }
                                if let (Some(left_const), Some(right_const), Some(row)) = (
                                    facts.get_const(left_register, global_consts),
                                    facts.get_const(right_register, global_consts),
                                    materialize_row,
                                ) && can_rewrite(row, 1, inst)
                                {
                                    rewriter.fold_to_constant(
                                        inst,
                                        destination,
                                        left_const ^ right_const,
                                        keys.materialize_i64,
                                        row,
                                        &mut facts,
                                        multi_def_vregs.contains(&destination),
                                    );
                                    return;
                                }
                                let pair = facts
                                    .get_const(right_register, global_consts)
                                    .map(|constant| (left_register, constant))
                                    .or_else(|| {
                                        facts
                                            .get_const(left_register, global_consts)
                                            .map(|constant| (right_register, constant))
                                    });
                                if let Some((base, constant)) = pair {
                                    if constant == 0
                                        && let Some(row) = copy_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        rewriter.fold_to_copy(
                                            inst,
                                            base,
                                            destination,
                                            keys.copy_i64,
                                            row,
                                            &mut facts,
                                        );
                                        return;
                                    } else if can_encode_logical_imm(constant)
                                        && let Some(row) = extend_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::BitwiseXorI64Immediate {
                                                mask: constant,
                                            },
                                            keys.extend_integer_word,
                                            row,
                                            &[base, destination],
                                        );
                                    }
                                }
                                facts.clear_destination(destination);
                                return;
                            }
                            SelectedInstructionKind::BitwiseOrI64 if inst.operands.len() == 3 => {
                                let left_register = inst.operands[0].virtual_register;
                                let right_register = inst.operands[1].virtual_register;
                                let destination = inst.operands[2].virtual_register;
                                if left_register == right_register
                                    && let Some(row) = copy_row
                                    && can_rewrite(row, 2, inst)
                                {
                                    rewriter.fold_to_copy(
                                        inst,
                                        left_register,
                                        destination,
                                        keys.copy_i64,
                                        row,
                                        &mut facts,
                                    );
                                    return;
                                }
                                if let (Some(left_const), Some(right_const), Some(row)) = (
                                    facts.get_const(left_register, global_consts),
                                    facts.get_const(right_register, global_consts),
                                    materialize_row,
                                ) && can_rewrite(row, 1, inst)
                                {
                                    rewriter.fold_to_constant(
                                        inst,
                                        destination,
                                        left_const | right_const,
                                        keys.materialize_i64,
                                        row,
                                        &mut facts,
                                        multi_def_vregs.contains(&destination),
                                    );
                                    return;
                                }
                                let pair = facts
                                    .get_const(right_register, global_consts)
                                    .map(|constant| (left_register, constant))
                                    .or_else(|| {
                                        facts
                                            .get_const(left_register, global_consts)
                                            .map(|constant| (right_register, constant))
                                    });
                                if let Some((base, constant)) = pair {
                                    if constant == 0
                                        && let Some(row) = copy_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        rewriter.fold_to_copy(
                                            inst,
                                            base,
                                            destination,
                                            keys.copy_i64,
                                            row,
                                            &mut facts,
                                        );
                                        return;
                                    } else if constant == u64::MAX
                                        && let Some(row) = materialize_row
                                        && can_rewrite(row, 1, inst)
                                    {
                                        rewriter.fold_to_constant(
                                            inst,
                                            destination,
                                            u64::MAX,
                                            keys.materialize_i64,
                                            row,
                                            &mut facts,
                                            multi_def_vregs.contains(&destination),
                                        );
                                        return;
                                    } else if can_encode_logical_imm(constant)
                                        && let Some(row) = extend_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::BitwiseOrI64Immediate {
                                                mask: constant,
                                            },
                                            keys.extend_integer_word,
                                            row,
                                            &[base, destination],
                                        );
                                    }
                                }
                                facts.clear_destination(destination);
                                return;
                            }
                            SelectedInstructionKind::WrappingMultiplyI64
                            | SelectedInstructionKind::ExactMultiplyI64 { .. }
                                if inst.operands.len() == 3 =>
                            {
                                let left_register = inst.operands[0].virtual_register;
                                let right_register = inst.operands[1].virtual_register;
                                let destination = inst.operands[2].virtual_register;
                                if let (Some(&left_const), Some(&right_const), Some(row)) = (
                                    facts.consts.get(&left_register),
                                    facts.consts.get(&right_register),
                                    materialize_row,
                                ) && can_rewrite(row, 1, inst)
                                {
                                    rewriter.fold_to_constant(
                                        inst,
                                        destination,
                                        left_const.wrapping_mul(right_const),
                                        keys.materialize_i64,
                                        row,
                                        &mut facts,
                                        multi_def_vregs.contains(&destination),
                                    );
                                    return;
                                }
                                let pair = facts
                                    .consts
                                    .get(&right_register)
                                    .copied()
                                    .map(|constant| (left_register, constant))
                                    .or_else(|| {
                                        facts
                                            .consts
                                            .get(&left_register)
                                            .copied()
                                            .map(|constant| (right_register, constant))
                                    });
                                if let Some((base, constant)) = pair
                                    && let Some(row) = copy_row
                                    && can_rewrite(row, 2, inst)
                                {
                                    if constant == 1 {
                                        rewriter.fold_to_copy(
                                            inst,
                                            base,
                                            destination,
                                            keys.copy_i64,
                                            row,
                                            &mut facts,
                                        );
                                        return;
                                    } else if constant >= 2
                                        && constant.is_power_of_two()
                                        && let Some(row) = extend_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::ShiftLeftI64Immediate {
                                                shift: constant.trailing_zeros() as u8,
                                            },
                                            keys.extend_integer_word,
                                            row,
                                            &[base, destination],
                                        );
                                        facts.clear_destination(destination);
                                        return;
                                    }
                                }
                            }
                            SelectedInstructionKind::WrappingShiftLeftI64
                            | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                            | SelectedInstructionKind::WrappingShiftRightU64
                            | SelectedInstructionKind::ExactShiftRightU64 { .. }
                            | SelectedInstructionKind::WrappingShiftRightI64
                            | SelectedInstructionKind::ExactShiftRightI64 { .. }
                                if inst.operands.len() == 3 =>
                            {
                                let destination = inst.operands[2].virtual_register;
                                if try_fold_const_shift(
                                    inst,
                                    &mut facts,
                                    global_consts,
                                    keys,
                                    copy_row,
                                    extend_row,
                                    multi_def_vregs.contains(&destination),
                                    &can_rewrite,
                                    &mut rewriter,
                                ) {
                                    return;
                                }
                            }
                            SelectedInstructionKind::WrappingSubtractI64
                                if inst.operands.len() == 3 =>
                            {
                                let left_register = inst.operands[0].virtual_register;
                                let right_register = inst.operands[1].virtual_register;
                                let destination = inst.operands[2].virtual_register;
                                if left_register == right_register
                                    && let Some(row) = materialize_row
                                    && can_rewrite(row, 1, inst)
                                {
                                    rewriter.fold_to_constant(
                                        inst,
                                        destination,
                                        0,
                                        keys.materialize_i64,
                                        row,
                                        &mut facts,
                                        multi_def_vregs.contains(&destination),
                                    );
                                    return;
                                }
                                if let (Some(left_const), Some(right_const), Some(row)) = (
                                    facts.get_const(left_register, global_consts),
                                    facts.get_const(right_register, global_consts),
                                    materialize_row,
                                ) && can_rewrite(row, 1, inst)
                                {
                                    rewriter.fold_to_constant(
                                        inst,
                                        destination,
                                        left_const.wrapping_sub(right_const),
                                        keys.materialize_i64,
                                        row,
                                        &mut facts,
                                        multi_def_vregs.contains(&destination),
                                    );
                                    return;
                                }
                                if let Some(constant) =
                                    facts.get_const(right_register, global_consts)
                                {
                                    if constant == 0
                                        && let Some(row) = copy_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        rewriter.fold_to_copy(
                                            inst,
                                            left_register,
                                            destination,
                                            keys.copy_i64,
                                            row,
                                            &mut facts,
                                        );
                                        return;
                                    } else if environment.admits_scalar_unsigned_immediate(constant)
                                        && let Some(row) = sub_imm_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::WrappingSubtractI64Immediate {
                                                immediate: selected_instructions::SelectedInt64Immediate::unsigned(constant),
                                            },
                                            keys.subtract_i64_immediate,
                                            row,
                                            &[left_register, destination],
                                        );
                                        facts.clear_destination(destination);
                                        return;
                                    } else if is_x86_64
                                        && let Ok(offset) =
                                            i32::try_from(constant.wrapping_neg() as i64)
                                        && let Some(row) = add_imm_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::WrappingAddI64Immediate {
                                                offset,
                                            },
                                            keys.add_i64_immediate,
                                            row,
                                            &[left_register, destination],
                                        );
                                        facts.clear_destination(destination);
                                        return;
                                    }
                                }
                            }
                            SelectedInstructionKind::WrappingAddI64
                            | SelectedInstructionKind::ByteViewAddress
                                if inst.operands.len() == 3 =>
                            {
                                let left_register = inst.operands[0].virtual_register;
                                let right_register = inst.operands[1].virtual_register;
                                let destination = inst.operands[2].virtual_register;
                                if let (Some(&left_const), Some(&right_const), Some(row)) = (
                                    facts.consts.get(&left_register),
                                    facts.consts.get(&right_register),
                                    materialize_row,
                                ) && can_rewrite(row, 1, inst)
                                {
                                    rewriter.fold_to_constant(
                                        inst,
                                        destination,
                                        left_const.wrapping_add(right_const),
                                        keys.materialize_i64,
                                        row,
                                        &mut facts,
                                        multi_def_vregs.contains(&destination),
                                    );
                                    return;
                                }
                                let immediate_pair = facts
                                    .get_const(right_register, global_consts)
                                    .map(|constant| (left_register, constant))
                                    .or_else(|| {
                                        facts
                                            .get_const(left_register, global_consts)
                                            .map(|constant| (right_register, constant))
                                    });
                                if let Some((base, constant)) = immediate_pair {
                                    if constant == 0
                                        && let Some(row) = copy_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        rewriter.fold_to_copy(
                                            inst,
                                            base,
                                            destination,
                                            keys.copy_i64,
                                            row,
                                            &mut facts,
                                        );
                                        return;
                                    } else if architecture == target::Architecture::Aarch64
                                        && constant > 4095
                                        && matches!(
                                            inst.kind,
                                            SelectedInstructionKind::WrappingAddI64
                                        )
                                        && environment.admits_scalar_unsigned_immediate(constant)
                                        && let Some(row) = add_imm_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        // Keep page-sized scalar sums visible as arithmetic to the DAG.
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::WrappingAddI64Immediate {
                                                offset: constant as i32,
                                            },
                                            keys.add_i64_immediate,
                                            row,
                                            &[base, destination],
                                        );
                                        facts.clear_destination(destination);
                                        return;
                                    } else if environment.admits_scalar_unsigned_immediate(constant)
                                        && let (Some(key), Some(row)) =
                                            (address_offset_key, address_offset_row)
                                        && can_rewrite(row, 2, inst)
                                    {
                                        let base_linear_offset =
                                            facts.linear_offset.get(&base).copied();
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::AddressOffset {
                                                byte_offset: constant as u32,
                                            },
                                            key,
                                            row,
                                            &[base, destination],
                                        );
                                        facts.clear_destination(destination);
                                        if !multi_def_vregs.contains(&destination)
                                            && !multi_def_vregs.contains(&base)
                                        {
                                            let (root, base_offset) =
                                                base_linear_offset.unwrap_or((base, 0));
                                            if let Some(total) = base_offset.checked_add(constant) {
                                                facts
                                                    .linear_offset
                                                    .insert(destination, (root, total));
                                            }
                                        }
                                        return;
                                    } else if is_x86_64
                                        && matches!(
                                            inst.kind,
                                            SelectedInstructionKind::WrappingAddI64
                                        )
                                        && let Ok(offset) = i32::try_from(constant as i64)
                                        && let Some(row) = add_imm_row
                                        && can_rewrite(row, 2, inst)
                                    {
                                        rewriter.rewrite(
                                            inst,
                                            SelectedInstructionKind::WrappingAddI64Immediate {
                                                offset,
                                            },
                                            keys.add_i64_immediate,
                                            row,
                                            &[base, destination],
                                        );
                                        facts.clear_destination(destination);
                                        return;
                                    }
                                }
                                if matches!(inst.kind, SelectedInstructionKind::ByteViewAddress)
                                    && !multi_def_vregs.contains(&destination)
                                {
                                    // Reassociate `ByteViewAddress(base, idx + C)` into
                                    // `AddressOffset(ByteViewAddress(base, idx), C)` when
                                    // `ByteViewAddress(base, idx)` is already computed in this block.
                                    let reassoc = [
                                        (left_register, right_register),
                                        (right_register, left_register),
                                    ]
                                    .into_iter()
                                    .find_map(
                                        |(pointer_operand, index_operand)| {
                                            let &(root_index, linear_off) =
                                                facts.linear_offset.get(&index_operand)?;
                                            let base_ptr = numbers
                                                .get(Key::address(pointer_operand, root_index))?
                                                .register;
                                            Some((base_ptr, linear_off))
                                        },
                                    );
                                    if let Some((base_ptr, reassoc_offset)) = reassoc
                                        && is_pure_scalar_provenance(inst.provenance)
                                    {
                                        if reassoc_offset == 0
                                            && let Some(row) = copy_row
                                            && can_rewrite(row, 2, inst)
                                        {
                                            rewriter.fold_to_copy(
                                                inst,
                                                base_ptr,
                                                destination,
                                                keys.copy_i64,
                                                row,
                                                &mut facts,
                                            );
                                            return;
                                        } else if environment
                                            .admits_scalar_unsigned_immediate(reassoc_offset)
                                            && let (Some(key), Some(row)) =
                                                (address_offset_key, address_offset_row)
                                            && can_rewrite(row, 2, inst)
                                        {
                                            rewriter.rewrite(
                                                inst,
                                                SelectedInstructionKind::AddressOffset {
                                                    byte_offset: reassoc_offset as u32,
                                                },
                                                key,
                                                row,
                                                &[base_ptr, destination],
                                            );
                                            facts.clear_destination(destination);
                                            facts
                                                .linear_offset
                                                .insert(destination, (base_ptr, reassoc_offset));
                                            return;
                                        }
                                    }
                                    if !multi_def_vregs.contains(&left_register)
                                        && !multi_def_vregs.contains(&right_register)
                                    {
                                        numbers.record(
                                            Key::address(left_register, right_register),
                                            destination,
                                            instruction_index,
                                        );
                                    }
                                }
                            }
                            // Selection folds exact add/sub literals while it can prove the
                            // original operand identity. A propagated register constant
                            // here may instead name a copy, join or widening.
                            SelectedInstructionKind::CompareI64 if inst.operands.len() == 2 => {
                                let left_register = inst.operands[0].virtual_register;
                                let right_register = inst.operands[1].virtual_register;
                                if let Some(constant) =
                                    facts.get_const(right_register, global_consts)
                                    && let Some((kind, key, row)) = select_compare_immediate(
                                        constant,
                                        environment,
                                        is_x86_64,
                                        keys,
                                        compare_zero_row,
                                        compare_immediate_row,
                                        inst,
                                        &can_rewrite,
                                    )
                                {
                                    rewriter.rewrite(inst, kind, key, row, &[left_register]);
                                    return;
                                } else if left_register != right_register
                                    && let Some(constant) =
                                        facts.get_const(left_register, global_consts)
                                    && let Some((kind, key, row)) = select_compare_immediate(
                                        constant,
                                        environment,
                                        is_x86_64,
                                        keys,
                                        compare_zero_row,
                                        compare_immediate_row,
                                        inst,
                                        &can_rewrite,
                                    )
                                {
                                    pending_commuted_compare = Some((
                                        instruction_index,
                                        left_register,
                                        right_register,
                                        kind,
                                        key,
                                        row,
                                    ));
                                }
                            }
                            SelectedInstructionKind::LoadPacked { .. }
                            | SelectedInstructionKind::StorePacked { .. }
                            | SelectedInstructionKind::Store { .. }
                            | SelectedInstructionKind::AddressOffset { .. }
                            | SelectedInstructionKind::ByteViewAddress
                            | SelectedInstructionKind::Load64Indexed
                            | SelectedInstructionKind::LoadIndexed { .. }
                            | SelectedInstructionKind::StoreIndexed { .. }
                            | SelectedInstructionKind::CompareMemI64 { .. }
                            | SelectedInstructionKind::CompareMemI64Immediate { .. }
                            | SelectedInstructionKind::AddMemI64 { .. }
                            | SelectedInstructionKind::Load64 { .. }
                            | SelectedInstructionKind::Load64Pair { .. }
                            | SelectedInstructionKind::Store64Pair { .. }
                            | SelectedInstructionKind::Store64 { .. }
                            | SelectedInstructionKind::Load64Frame { .. }
                            | SelectedInstructionKind::Store8Frame { .. }
                            | SelectedInstructionKind::Store16Frame { .. }
                            | SelectedInstructionKind::Store32Frame { .. }
                            | SelectedInstructionKind::LoadFloat64Frame { .. }
                            | SelectedInstructionKind::StoreFloat64Frame { .. }
                            | SelectedInstructionKind::FrameAddress { .. }
                            | SelectedInstructionKind::ImageAddress { .. }
                            | SelectedInstructionKind::MaterializeI64 { .. }
                            | SelectedInstructionKind::CopyI64
                            | selected_instructions::selected_instruction_family!(packed_memory)
                            | selected_instructions::selected_instruction_family!(packed_float)
                            | selected_instructions::selected_instruction_family!(
                                packed_integer_arithmetic
                            )
                            | selected_instructions::selected_instruction_family!(packed_shifts)
                            | selected_instructions::selected_instruction_family!(
                                packed_width_changes
                            )
                            | selected_instructions::selected_instruction_family!(
                                packed_permutation
                            )
                            | selected_instructions::selected_instruction_family!(packed_bitwise)
                            | selected_instructions::selected_instruction_family!(
                                packed_register
                            )
                            | selected_instructions::selected_instruction_family!(scalar_float)
                            | selected_instructions::selected_instruction_family!(system)
                            | selected_instructions::selected_instruction_family!(byte_sequence)
                            | selected_instructions::selected_instruction_family!(branch)
                            | selected_instructions::selected_instruction_family!(call_return)
                            | selected_instructions::selected_instruction_family!(comparison)
                            | selected_instructions::selected_instruction_family!(bit_count)
                            | selected_instructions::selected_instruction_family!(shift)
                            | selected_instructions::selected_instruction_family!(extension)
                            | selected_instructions::selected_instruction_family!(bitwise)
                            | selected_instructions::selected_instruction_family!(division)
                            | selected_instructions::selected_instruction_family!(
                                integer_arithmetic
                            ) => {}
                        }
                    } else if is_fixed_count_shift {
                        let destination = inst.operands[2].virtual_register;
                        if try_fold_const_shift(
                            inst,
                            &mut facts,
                            global_consts,
                            keys,
                            copy_row,
                            extend_row,
                            multi_def_vregs.contains(&destination),
                            &can_rewrite,
                            &mut rewriter,
                        ) {
                            return;
                        }
                    }
                    // Elide redundant `& 63` (`BitwiseAndI64Mask { width: 6 }`) on wrapping 64-bit
                    // register shift counts: AArch64 `lslv`/`lsrv`/`asrv` and x86-64 64-bit
                    // `shl`/`shr`/`sar` already mask the shift count by `& 63` in hardware.
                    // Exact shifts carry a checked proof obligation over the masked count operand,
                    // so their count operand identity must stay intact for fact-transport auditing.
                    if matches!(
                        inst.kind,
                        SelectedInstructionKind::WrappingShiftLeftI64
                            | SelectedInstructionKind::WrappingShiftRightU64
                            | SelectedInstructionKind::WrappingShiftRightI64
                    ) && inst.operands.len() == 3
                        && inst.operands[1].access == RegisterOperandAccess::Use
                        && inst.operands[1].tied_to.is_none()
                        && !inst.operands[1].early_clobber
                        && !inst
                            .operands
                            .iter()
                            .any(|operand| operand.tied_to == Some(1))
                    {
                        let right_register = inst.operands[1].virtual_register;
                        if let Some(&unmasked_count) = facts
                            .masked_mod64
                            .get(&right_register)
                            .or_else(|| global_masked_mod64.get(&right_register))
                            && !multi_def_vregs.contains(&unmasked_count)
                        {
                            inst.operands[1].virtual_register = unmasked_count;
                            *rewriter.rewritten = true;
                            if let Some(&(mask_block_index, _)) = mask6_defs.get(&right_register)
                                && mask_block_index == block_index
                            {
                                folded_mask6_into
                                    .insert_first(right_register, (block_index, instruction_index));
                            }
                        }
                    }
                    for operand in inst.operands.iter() {
                        if matches!(
                            operand.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            facts.clear_destination(operand.virtual_register);
                        }
                    }
                })();
            }
            for operand in row.operands.iter().filter(|operand| operand.access.reads()) {
                *use_count.get_or_insert_with(operand.virtual_register.0, || 0) += 1;
            }
            if rewritten_flag {
                output.kind = row.kind;
                if let Some(key) = row.constraint {
                    output.constraint = key;
                }
                output.implicit_uses = row.implicit_uses;
                output.implicit_defs = row.implicit_defs;
                output.clobbers = row.clobbers;
                outcome.mutated = true;
                if !outcome.touched_addr_or_mem
                    && (kind_may_affect_slot_analysis(old_kind)
                        || kind_may_affect_slot_analysis(output.kind))
                {
                    outcome.touched_addr_or_mem = true;
                }
            }
            outcome.boolean_branches.observe_inst(output, flag_units);
            if matches!(output.kind, SelectedInstructionKind::MaterializeI64 { .. }) {
                has_materialize_i64 = true;
            } else if matches!(output.kind, SelectedInstructionKind::CopyI64)
                && output.operands.len() == 2
            {
                let source = output.operands[0].virtual_register;
                let destination = output.operands[1].virtual_register;
                if !facts.consts.contains_key(&source) && !global_consts.contains_key(&source) {
                    cross_block_copy_dsts.insert(destination.0);
                }
            } else if !outcome.has_const_branch_candidate
                && matches!(output.kind, SelectedInstructionKind::CompareI64)
                && output.operands.len() == 2
            {
                let left_register = output.operands[0].virtual_register;
                let right_register = output.operands[1].virtual_register;
                let left_is_const = facts.consts.contains_key(&left_register)
                    || global_consts.contains_key(&left_register);
                let right_is_const = facts.consts.contains_key(&right_register)
                    || global_consts.contains_key(&right_register);
                if left_is_const && right_is_const {
                    outcome.has_const_branch_candidate = true;
                } else {
                    deferred_const_compares.push((left_register, Some(right_register)));
                }
            } else if !outcome.has_const_branch_candidate
                && matches!(
                    output.kind,
                    SelectedInstructionKind::CompareI64Immediate { .. }
                        | SelectedInstructionKind::CompareI64Zero
                )
                && output.operands.len() == 1
            {
                let left_register = output.operands[0].virtual_register;
                if facts.consts.contains_key(&left_register)
                    || global_consts.contains_key(&left_register)
                {
                    outcome.has_const_branch_candidate = true;
                } else {
                    deferred_const_compares.push((left_register, None));
                }
            } else if let SelectedInstructionKind::ShiftLeftI64Immediate { shift } = output.kind {
                if (1..=63).contains(&shift) {
                    saw_shl = true;
                }
            } else if let SelectedInstructionKind::ShiftRightU64Immediate { shift } = output.kind {
                if (1..=63).contains(&shift) {
                    saw_shr = true;
                }
            } else if saw_shl
                && saw_shr
                && matches!(
                    output.kind,
                    SelectedInstructionKind::BitwiseOrI64
                        | SelectedInstructionKind::BitwiseXorI64
                        | SelectedInstructionKind::WrappingAddI64
                )
            {
                outcome.has_rotate_candidate = true;
            } else if matches!(
                output.kind,
                SelectedInstructionKind::Store { byte_size: 4, .. }
                    | SelectedInstructionKind::Store32Frame { .. }
                    | SelectedInstructionKind::PackedStore32 { .. }
                    | SelectedInstructionKind::PackedStore64 { .. }
                    | SelectedInstructionKind::PackedStore128 { .. }
                    | SelectedInstructionKind::PackedStore128Frame { .. }
            ) {
                saw_split_store = true;
            } else if matches!(
                output.kind,
                SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::Load64Frame { .. }
                    | SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Load32Frame { .. }
                    | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
            ) {
                saw_forward_load = true;
            }
        }
        if saw_split_store && saw_forward_load {
            outcome.has_split_store_block = true;
        }
        if let Some((compare_index, lhs_const, right_register, new_kind, new_key, new_row)) =
            pending_commuted_compare
            && commute_branch_for_swapped_compare(
                &mut block.terminator,
                &block.instructions[compare_index].implicit_defs,
            )
        {
            let comparison_instruction = &mut block.instructions[compare_index];
            let reads = use_count
                .get_mut(lhs_const.0)
                .expect("commuted left operand");
            *reads -= 1;
            if const_defs.contains_key(&lhs_const) {
                folded_into.insert_first(lhs_const, (block_index, compare_index));
            }
            comparison_instruction.kind = new_kind;
            comparison_instruction.constraint = new_key;
            comparison_instruction.operands = make_operands(new_row, &[right_register]).into();
            comparison_instruction.implicit_uses = new_row.implicit_uses.as_slice().into();
            comparison_instruction.implicit_defs = new_row.implicit_defs.as_slice().into();
            comparison_instruction.clobbers = new_row.clobbers.as_slice().into();
            outcome.mutated = true;
        }
        let term_inst = terminator_instruction(&block.terminator);
        outcome
            .boolean_branches
            .observe_terminator(block, term_inst, flag_units);
        if !outcome.has_const_branch_candidate
            && matches!(
                term_inst.kind,
                SelectedInstructionKind::BranchIfNonZeroI64
                    | SelectedInstructionKind::BranchIfZeroI64
            )
            && term_inst.operands.len() == 1
        {
            let register = term_inst.operands[0].virtual_register;
            if facts.consts.contains_key(&register) || global_consts.contains_key(&register) {
                outcome.has_const_branch_candidate = true;
            } else {
                deferred_const_compares.push((register, None));
            }
        }
    }
    if !outcome.has_const_branch_candidate && has_materialize_i64 {
        let maybe_global_const = |register: VirtualRegisterId| -> bool {
            global_consts.contains_key(&register) || cross_block_copy_dsts.contains(register.0)
        };
        for &(lhs, opt_rhs) in deferred_const_compares.iter() {
            if maybe_global_const(lhs) && opt_rhs.is_none_or(maybe_global_const) {
                outcome.has_const_branch_candidate = true;
                break;
            }
        }
    }

    if !folded_into.is_empty() || !folded_mask6_into.is_empty() {
        let function = rows.function_mut();
        let external = &mut scratch.external_uses;
        cleanup::collect_storage_uses(function, external);
        for block in &function.blocks {
            cleanup::collect_terminator_uses(block, external);
        }
        let used = |register: u32| {
            external.contains(register) || use_count.get(register).is_some_and(|count| *count != 0)
        };
        let settlements: Vec<(SelectedBlockId, usize)> = function
            .boundary_settlements
            .iter()
            .map(|settlement| (settlement.block, settlement.instruction_index as usize))
            .collect();
        let transfer_folded_provenance = |blocks: &mut selected_instructions::SelectedBlocks,
                                          src_b: usize,
                                          src_i: usize,
                                          cons_b: usize,
                                          cons_i: usize| {
            if src_b != cons_b || src_i >= cons_i {
                return;
            }
            let block_id = blocks[cons_b].id;
            let block_insts = &blocks[cons_b].instructions;
            let source_prov = &block_insts[src_i].provenance;
            if !source_prov.edges_slice().is_empty() || source_prov.has_any_obligations() {
                return;
            }
            if !source_prov.work_slice().is_empty() {
                if ((src_i + 1)..=cons_i)
                    .any(|between_index| is_work_motion_barrier(&block_insts[between_index]))
                    || settlements.iter().any(|&(blk, settlement_index)| {
                        blk == block_id && settlement_index >= src_i && settlement_index <= cons_i
                    })
                {
                    return;
                }
                let mut candidate = block_insts[cons_i].provenance.clone();
                merge_provenance_into(&mut candidate, source_prov.clone());
                if !candidate.work_settles_only_claimed_sites() {
                    return;
                }
            }
            let taken = std::mem::take(&mut blocks[src_b].instructions[src_i].provenance);
            merge_provenance_into(&mut blocks[cons_b].instructions[cons_i].provenance, taken);
        };
        for &(const_vreg, (cons_b, cons_i)) in folded_into.sorted_entries() {
            if used(const_vreg.0) || multi_def_vregs.contains(&const_vreg) {
                continue;
            }
            let Some(&(mat_b, mat_i)) = const_defs.get(&const_vreg) else {
                continue;
            };
            transfer_folded_provenance(&mut function.blocks, mat_b, mat_i, cons_b, cons_i);
        }
        for &(mask_vreg, (cons_b, cons_i)) in folded_mask6_into.sorted_entries() {
            if used(mask_vreg.0) || multi_def_vregs.contains(&mask_vreg) {
                continue;
            }
            let Some(&(mask_b, mask_i)) = mask6_defs.get(&mask_vreg) else {
                continue;
            };
            transfer_folded_provenance(&mut function.blocks, mask_b, mask_i, cons_b, cons_i);
        }
    }
    scratch.consts = consts;
    scratch.clean_bits = clean_bits;
    scratch.masked_mod64 = masked_mod64;
    scratch.linear_offset = linear_offset;
    outcome
}
