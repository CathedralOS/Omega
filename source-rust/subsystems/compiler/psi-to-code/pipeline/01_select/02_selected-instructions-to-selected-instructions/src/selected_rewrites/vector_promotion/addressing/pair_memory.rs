// Pairs adjacent AArch64 64-bit GPR and 128-bit vector loads/stores into `ldp`/`stp`
// (`Load64Pair`, `Store64Pair`, `PackedLoad128Pair`, `PackedStore128Pair`) across pure ALU
// and provably memory-disjoint intervening instructions.

use super::cleanup::merge_provenance_into;
use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

const MAX_PAIR_WINDOW: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
enum PairKind {
    Load64,
    Store64,
    PackedLoad128,
    PackedStore128,
    PackedStore128Streaming,
}

impl PairKind {
    const fn is_load(self) -> bool {
        matches!(self, Self::Load64 | Self::PackedLoad128)
    }

    const fn stride(self) -> u32 {
        match self {
            Self::Load64 | Self::Store64 => 8,
            Self::PackedLoad128 | Self::PackedStore128 | Self::PackedStore128Streaming => 16,
        }
    }

    const fn max_offset(self) -> u32 {
        match self {
            Self::Load64 | Self::Store64 => 504,
            Self::PackedLoad128 | Self::PackedStore128 | Self::PackedStore128Streaming => 1008,
        }
    }
}

#[derive(Clone, Copy)]
struct PairCandidate {
    kind: PairKind,
    base: VirtualRegisterId,
    val_or_dst: VirtualRegisterId,
    byte_offset: u32,
}

fn classify_candidate(instruction: &SelectedInstruction) -> Option<PairCandidate> {
    if instruction.operands.len() != 2
        || instruction.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
        || !instruction.implicit_uses.is_empty()
        || !instruction.implicit_defs.is_empty()
        || (!instruction.clobbers.is_empty()
            && !matches!(
                instruction.kind,
                SelectedInstructionKind::PackedStore128Streaming { .. }
            ))
        || !instruction.provenance.edges_slice().is_empty()
        || instruction.provenance.has_any_obligations()
    {
        return None;
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted AArch64 ldp/stp pairable load/store recognizer; other kinds return None.
    let (kind, byte_offset) = match instruction.kind {
        SelectedInstructionKind::Load64 { byte_offset } => (PairKind::Load64, byte_offset),
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size: 8,
        } => (PairKind::Store64, byte_offset),
        SelectedInstructionKind::PackedLoad128 { byte_offset } => {
            (PairKind::PackedLoad128, byte_offset)
        }
        SelectedInstructionKind::PackedStore128 { byte_offset } => {
            (PairKind::PackedStore128, byte_offset)
        }
        SelectedInstructionKind::PackedStore128Streaming { byte_offset } => {
            (PairKind::PackedStore128Streaming, byte_offset)
        }
        _ => return None,
    };
    Some(PairCandidate {
        kind,
        base: instruction.operands[0].virtual_register,
        val_or_dst: instruction.operands[1].virtual_register,
        byte_offset,
    })
}

fn inst_writes_vreg(
    instruction: &SelectedInstruction,
    virtual_register: VirtualRegisterId,
) -> bool {
    instruction
        .operands
        .iter()
        .any(|operand| operand.access.writes() && operand.virtual_register == virtual_register)
}

fn inst_touches_vreg(
    instruction: &SelectedInstruction,
    virtual_register: VirtualRegisterId,
) -> bool {
    instruction
        .operands
        .iter()
        .any(|operand| operand.virtual_register == virtual_register)
}

const fn intervals_disjoint(off1: u64, width1: u64, off2: u64, width2: u64) -> bool {
    let end1 = off1.checked_add(width1);
    let end2 = off2.checked_add(width2);
    match (end1, end2) {
        (Some(e1), Some(e2)) => e1 <= off2 || e2 <= off1,
        _ => false,
    }
}

fn block_has_two_pair_candidates(
    instructions: &[SelectedInstruction],
    has_load64: bool,
    has_store64: bool,
    has_vec_load: bool,
    has_vec_store: bool,
) -> bool {
    if instructions.len() < 2 {
        return false;
    }
    let mut found = 0usize;
    for instruction in instructions {
        if let Some(candidate) = classify_candidate(instruction) {
            let enabled = match candidate.kind {
                PairKind::Load64 => has_load64,
                PairKind::Store64 => has_store64,
                PairKind::PackedLoad128 => has_vec_load,
                PairKind::PackedStore128 | PairKind::PackedStore128Streaming => has_vec_store,
            };
            if enabled {
                found += 1;
                if found >= 2 {
                    return true;
                }
            }
        }
    }
    false
}

#[derive(Clone, Copy)]
enum SlotAccessOrigin {
    NonEscapingLocal(LocalStorageSlotId, u64),
    PreCallOutgoing(selected_instructions::OutgoingArgumentSlotId, u64),
}

#[derive(Clone, Copy)]
enum SlotOriginLookup {
    Known(SlotAccessOrigin),
    Overflow,
    None,
}

/// Computes `vreg -> FrameStorageSlotId + offset` for `FrameAddress` roots
/// within a block (propagated through single-block `CopyI64`/`AddressOffset`)
/// and tracks which `Local` slots never escape the function and which `Outgoing`
/// slots have not escaped before each instruction index in the current block.
struct BlockDisjointInfo<'a> {
    /// Sorted non-escaping local slots (never passed as a value/call/edge/escape op anywhere).
    non_escaping_locals: &'a [LocalStorageSlotId],
    /// Sorted outgoing slots that have cross-block, loop-carried, multi-def, or overflowing aliases.
    globally_escaped_outgoing: &'a [selected_instructions::OutgoingArgumentSlotId],
    /// Global non-escaping local pointers (defined in dominating blocks).
    global_local_ptrs: &'a StampMap<(LocalStorageSlotId, u64)>,
    /// Per-vreg tracked slot origin valid at the current point in the block.
    vreg_slot: StampMap<(FrameStorageSlotId, u64)>,
    /// For each `OutgoingArgumentSlotId` defined in this block, the earliest
    /// instruction index at which any pointer derived from it escapes (e.g., call
    /// argument or stored value), or `usize::MAX` if it does not escape in this block.
    outgoing_escape_idx: FlatMap<selected_instructions::OutgoingArgumentSlotId, usize>,
}

impl<'a> BlockDisjointInfo<'a> {
    fn new(
        vreg_len: usize,
        non_escaping_locals: &'a [LocalStorageSlotId],
        globally_escaped_outgoing: &'a [selected_instructions::OutgoingArgumentSlotId],
        global_local_ptrs: &'a StampMap<(LocalStorageSlotId, u64)>,
    ) -> Self {
        let mut vreg_slot = StampMap::new();
        vreg_slot.prepare_len(vreg_len);
        Self {
            non_escaping_locals,
            globally_escaped_outgoing,
            global_local_ptrs,
            vreg_slot,
            outgoing_escape_idx: FlatMap::new(),
        }
    }

    #[inline]
    fn is_non_escaping_local(&self, local: LocalStorageSlotId) -> bool {
        !self.non_escaping_locals.is_empty()
            && self.non_escaping_locals.binary_search(&local).is_ok()
    }

    #[inline]
    fn is_globally_escaped_outgoing(
        &self,
        outgoing_slot_id: selected_instructions::OutgoingArgumentSlotId,
    ) -> bool {
        !self.globally_escaped_outgoing.is_empty()
            && self
                .globally_escaped_outgoing
                .binary_search(&outgoing_slot_id)
                .is_ok()
    }

    /// Collects outgoing slots whose pointers appear in more than one block,
    /// cross block boundaries (including terminators/edges), are used before
    /// their defining instruction (e.g. self-loop backedges), or alias a
    /// multi-def register. Such slots must never be treated as block-local
    /// `PreCallOutgoing` slots.
    fn collect_globally_escaped_outgoing(
        function: &SelectedFunction,
        multi_def: &StampSet,
    ) -> Vec<selected_instructions::OutgoingArgumentSlotId> {
        if function.outgoing_arguments.is_empty() {
            return Vec::new();
        }
        let mut ptr_out: StampMap<(selected_instructions::OutgoingArgumentSlotId, usize, usize)> =
            StampMap::new();
        ptr_out.prepare_len(function.virtual_registers.len());
        let mut slot_block: FlatMap<selected_instructions::OutgoingArgumentSlotId, usize> =
            FlatMap::new();
        let mut escaped: Vec<selected_instructions::OutgoingArgumentSlotId> = Vec::new();
        let mut copies: Vec<(VirtualRegisterId, VirtualRegisterId, usize, usize)> = Vec::new();

        for (b_idx, block) in function.blocks.iter().enumerate() {
            for (i_idx, instruction) in block.instructions.iter().enumerate() {
                // Outgoing-slot pointer collection tracks only FrameAddress/CopyI64/AddressOffset.
                match instruction.kind {
                    SelectedInstructionKind::FrameAddress {
                        slot: packed_slot, ..
                    } if let FrameStorageSlotId::Outgoing(out) = packed_slot.expand()
                        && instruction.operands.len() == 1 =>
                    {
                        if let Some(&prev_b) = slot_block.get(&out) {
                            if prev_b != b_idx {
                                escaped.push(out);
                            }
                        } else {
                            slot_block.insert(out, b_idx);
                        }
                        let destination = instruction.operands[0].virtual_register;
                        if multi_def.contains(destination.0) {
                            escaped.push(out);
                        } else {
                            ptr_out.insert(destination.0, (out, b_idx, i_idx));
                        }
                    }
                    SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. }
                        if instruction.operands.len() == 2 =>
                    {
                        copies.push((
                            instruction.operands[0].virtual_register,
                            instruction.operands[1].virtual_register,
                            b_idx,
                            i_idx,
                        ));
                    }
                    SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(memory)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
                }
            }
        }

        loop {
            let mut progress = false;
            for &(source, destination, use_b, use_i) in &copies {
                if let Some(&(out, def_b, def_i)) = ptr_out.get(source.0) {
                    if use_b != def_b || use_i <= def_i || multi_def.contains(destination.0) {
                        escaped.push(out);
                    } else if let Some(&(existing_out, existing_b, _)) = ptr_out.get(destination.0)
                    {
                        if existing_out != out || existing_b != def_b {
                            escaped.push(out);
                            escaped.push(existing_out);
                        }
                    } else {
                        ptr_out.insert(destination.0, (out, use_b, use_i));
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }

        for (b_idx, block) in function.blocks.iter().enumerate() {
            for (i_idx, instruction) in block.instructions.iter().enumerate() {
                for operand in &instruction.operands {
                    if operand.access.reads()
                        && let Some(&(out, def_b, def_i)) = ptr_out.get(operand.virtual_register.0)
                        && (b_idx != def_b || i_idx <= def_i)
                    {
                        escaped.push(out);
                    }
                }
            }
            let term = terminator_instruction(&block.terminator);
            for operand in &term.operands {
                if let Some(&(out, _, _)) = ptr_out.get(operand.virtual_register.0) {
                    escaped.push(out);
                }
            }
            for succ in terminator_successors(&block.terminator) {
                successor_registers(succ, |role, reg| {
                    if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                        && let Some(&(out, _, _)) = ptr_out.get(reg.0)
                    {
                        escaped.push(out);
                    }
                });
            }
        }

        if !escaped.is_sorted() {
            escaped.sort_unstable();
        }
        escaped.dedup();
        escaped
    }

    fn collect_non_escaping_locals(
        function: &SelectedFunction,
        multi_def: &StampSet,
    ) -> Vec<LocalStorageSlotId> {
        if function.local_storage_slots.is_empty() {
            return Vec::new();
        }
        let mut ptr_slot: StampMap<LocalStorageSlotId> = StampMap::new();
        ptr_slot.prepare_len(function.virtual_registers.len());
        let mut escaped: Vec<LocalStorageSlotId> = Vec::new();
        let mark_escaped = |escaped: &mut Vec<LocalStorageSlotId>, slot: LocalStorageSlotId| {
            escaped.push(slot);
        };

        // Pass 1: collect all FrameAddress(Local(_)) roots and forward through CopyI64/AddressOffset.
        let mut copies: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
        for block in &function.blocks {
            for inst in &block.instructions {
                // Local-slot pointer collection tracks only FrameAddress/CopyI64/AddressOffset.
                match inst.kind {
                    SelectedInstructionKind::FrameAddress {
                        slot: packed_slot, ..
                    } if let FrameStorageSlotId::Local(local) = packed_slot.expand()
                        && inst.operands.len() == 1 =>
                    {
                        let destination = inst.operands[0].virtual_register;
                        if multi_def.contains(destination.0) {
                            mark_escaped(&mut escaped, local);
                        } else {
                            ptr_slot.insert(destination.0, local);
                        }
                    }
                    SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. }
                        if inst.operands.len() == 2 =>
                    {
                        copies.push((
                            inst.operands[0].virtual_register,
                            inst.operands[1].virtual_register,
                        ));
                    }
                    SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(memory)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
                }
            }
        }
        loop {
            let mut progress = false;
            for &(source, destination) in &copies {
                if let Some(&local) = ptr_slot.get(source.0) {
                    if multi_def.contains(destination.0) {
                        mark_escaped(&mut escaped, local);
                    } else if let Some(&existing) = ptr_slot.get(destination.0) {
                        if existing != local {
                            mark_escaped(&mut escaped, local);
                            mark_escaped(&mut escaped, existing);
                        }
                    } else {
                        ptr_slot.insert(destination.0, local);
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }

        // Pass 2: any use of a tracked local pointer other than operand 0 of a
        // pointer memory op, CopyI64, or AddressOffset marks that local slot escaped.
        for block in &function.blocks {
            for inst in &block.instructions {
                for (operand_index, operand) in inst.operands.iter().enumerate() {
                    if !operand.access.reads() {
                        continue;
                    }
                    let Some(&local) = ptr_slot.get(operand.virtual_register.0) else {
                        continue;
                    };
                    let safe_use = operand_index == 0
                        && (inst.kind.pointer_access().is_some()
                            || matches!(
                                inst.kind,
                                SelectedInstructionKind::CopyI64
                                    | SelectedInstructionKind::AddressOffset { .. }
                            ));
                    if !safe_use {
                        mark_escaped(&mut escaped, local);
                    }
                }
            }
            let term = terminator_instruction(&block.terminator);
            for operand in &term.operands {
                if let Some(&local) = ptr_slot.get(operand.virtual_register.0) {
                    mark_escaped(&mut escaped, local);
                }
            }
            for succ in terminator_successors(&block.terminator) {
                for binding in &succ.structural_bindings {
                    if let selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Local(local),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Local(local),
                        ..
                    } = binding.transport
                    {
                        mark_escaped(&mut escaped, local);
                    }
                }
                successor_registers(succ, |role, reg| {
                    if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                        && let Some(&local) = ptr_slot.get(reg.0)
                    {
                        mark_escaped(&mut escaped, local);
                    }
                });
            }
        }

        if !escaped.is_sorted() {
            escaped.sort_unstable();
        }
        escaped.dedup();

        let mut non_escaping: Vec<LocalStorageSlotId> = function
            .local_storage_slots
            .iter()
            .map(|slot| slot.id)
            .filter(|id| escaped.binary_search(id).is_err())
            .collect();
        if !non_escaping.is_sorted() {
            non_escaping.sort_unstable();
        }
        non_escaping.dedup();
        non_escaping
    }

    fn reset_for_block(&mut self, instructions: &[SelectedInstruction], multi_def: &StampSet) {
        self.vreg_slot.clear();
        self.outgoing_escape_idx.clear();

        // Track block-local FrameAddress(Outgoing/Local) definitions and copies.
        for (instruction_index, instruction) in instructions.iter().enumerate() {
            // Block-local slot pointer tracking recognizes only FrameAddress/CopyI64/AddressOffset.
            match instruction.kind {
                SelectedInstructionKind::FrameAddress { slot, byte_offset }
                    if instruction.operands.len() == 1 =>
                {
                    let destination = instruction.operands[0].virtual_register;
                    if !multi_def.contains(destination.0) {
                        match slot.expand() {
                            FrameStorageSlotId::Local(local)
                                if self.is_non_escaping_local(local) =>
                            {
                                self.vreg_slot
                                    .insert(destination.0, (slot.expand(), u64::from(byte_offset)));
                            }
                            FrameStorageSlotId::Outgoing(out)
                                if !self.is_globally_escaped_outgoing(out) =>
                            {
                                self.vreg_slot
                                    .insert(destination.0, (slot.expand(), u64::from(byte_offset)));
                                self.outgoing_escape_idx.entry(out).or_insert(usize::MAX);
                            }
                            FrameStorageSlotId::Outgoing(out) => {
                                self.outgoing_escape_idx.insert(out, 0);
                            }
                            FrameStorageSlotId::Local(_)
                            | FrameStorageSlotId::ActivationBase
                            | FrameStorageSlotId::Incoming { .. } => {}
                        }
                    } else if let FrameStorageSlotId::Outgoing(out) = slot.expand() {
                        self.outgoing_escape_idx.insert(out, 0);
                    }
                }
                SelectedInstructionKind::CopyI64 if instruction.operands.len() == 2 => {
                    let source = instruction.operands[0].virtual_register;
                    let destination = instruction.operands[1].virtual_register;
                    let origin = self.vreg_slot.get(source.0).copied().or_else(|| {
                        self.global_local_ptrs
                            .get(source.0)
                            .map(|&(local_slot, local_offset)| {
                                (FrameStorageSlotId::Local(local_slot), local_offset)
                            })
                    });
                    if let Some(entry) = origin {
                        if !multi_def.contains(destination.0) {
                            self.vreg_slot.insert(destination.0, entry);
                        } else if let FrameStorageSlotId::Outgoing(out) = entry.0 {
                            let esc = self.outgoing_escape_idx.entry(out).or_insert(usize::MAX);
                            *esc = (*esc).min(instruction_index);
                        }
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if instruction.operands.len() == 2 =>
                {
                    let source = instruction.operands[0].virtual_register;
                    let destination = instruction.operands[1].virtual_register;
                    let origin = self.vreg_slot.get(source.0).copied().or_else(|| {
                        self.global_local_ptrs
                            .get(source.0)
                            .map(|&(local_slot, local_offset)| {
                                (FrameStorageSlotId::Local(local_slot), local_offset)
                            })
                    });
                    if let Some((slot, origin_offset)) = origin {
                        if !multi_def.contains(destination.0)
                            && let Some(sum) = origin_offset.checked_add(u64::from(byte_offset))
                        {
                            self.vreg_slot.insert(destination.0, (slot, sum));
                        } else if let FrameStorageSlotId::Outgoing(out) = slot {
                            let esc = self.outgoing_escape_idx.entry(out).or_insert(usize::MAX);
                            *esc = (*esc).min(instruction_index);
                        }
                    }
                }
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
                | selected_instructions::selected_instruction_family!(packed_memory)
                | selected_instructions::selected_instruction_family!(packed_float)
                | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
                | selected_instructions::selected_instruction_family!(packed_shifts)
                | selected_instructions::selected_instruction_family!(packed_width_changes)
                | selected_instructions::selected_instruction_family!(packed_permutation)
                | selected_instructions::selected_instruction_family!(packed_bitwise)
                | selected_instructions::selected_instruction_family!(packed_register)
                | selected_instructions::selected_instruction_family!(scalar_float)
                | selected_instructions::selected_instruction_family!(system)
                | selected_instructions::selected_instruction_family!(byte_sequence)
                | selected_instructions::selected_instruction_family!(frame_access)
                | selected_instructions::selected_instruction_family!(memory)
                | selected_instructions::selected_instruction_family!(branch)
                | selected_instructions::selected_instruction_family!(call_return)
                | selected_instructions::selected_instruction_family!(comparison)
                | selected_instructions::selected_instruction_family!(bit_count)
                | selected_instructions::selected_instruction_family!(shift)
                | selected_instructions::selected_instruction_family!(extension)
                | selected_instructions::selected_instruction_family!(bitwise)
                | selected_instructions::selected_instruction_family!(division)
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
            }

            // Record the first index where an Outgoing slot address escapes.
            if !self.outgoing_escape_idx.is_empty() {
                for (operand_index, operand) in instruction.operands.iter().enumerate() {
                    if !operand.access.reads() {
                        continue;
                    }
                    if let Some(&(FrameStorageSlotId::Outgoing(out), _)) =
                        self.vreg_slot.get(operand.virtual_register.0)
                    {
                        let safe_use = operand_index == 0
                            && (instruction.kind.pointer_access().is_some()
                                || matches!(
                                    instruction.kind,
                                    SelectedInstructionKind::CopyI64
                                        | SelectedInstructionKind::AddressOffset { .. }
                                ));
                        if !safe_use && let Some(esc) = self.outgoing_escape_idx.get_mut(&out) {
                            *esc = (*esc).min(instruction_index);
                        }
                    }
                }
            }
        }
    }

    fn slot_origin_at(
        &self,
        pointer_register: VirtualRegisterId,
        extra_offset: u32,
        before_index: usize,
    ) -> SlotOriginLookup {
        let Some((slot, base_off)) =
            self.vreg_slot.get(pointer_register.0).copied().or_else(|| {
                self.global_local_ptrs
                    .get(pointer_register.0)
                    .map(|&(local_slot, local_offset)| {
                        (FrameStorageSlotId::Local(local_slot), local_offset)
                    })
            })
        else {
            return SlotOriginLookup::None;
        };
        let Some(total) = base_off.checked_add(u64::from(extra_offset)) else {
            return SlotOriginLookup::Overflow;
        };
        match slot {
            FrameStorageSlotId::Local(local) if self.is_non_escaping_local(local) => {
                SlotOriginLookup::Known(SlotAccessOrigin::NonEscapingLocal(local, total))
            }
            FrameStorageSlotId::Outgoing(out) if !self.is_globally_escaped_outgoing(out) => {
                let esc = self.outgoing_escape_idx.get(&out).copied().unwrap_or(0);
                if before_index < esc {
                    SlotOriginLookup::Known(SlotAccessOrigin::PreCallOutgoing(out, total))
                } else {
                    SlotOriginLookup::None
                }
            }
            FrameStorageSlotId::Local(_)
            | FrameStorageSlotId::Outgoing(_)
            | FrameStorageSlotId::ActivationBase
            | FrameStorageSlotId::Incoming { .. } => SlotOriginLookup::None,
        }
    }

    fn direct_frame_origin(
        &self,
        instruction: &SelectedInstruction,
        before_index: usize,
    ) -> Option<(SlotAccessOrigin, u64)> {
        let (slot, _writes, byte_offset, width) = instruction.kind.direct_frame_access()?;
        let width = u64::try_from(width).ok()?;
        let origin = match slot {
            FrameStorageSlotId::Local(local) if self.is_non_escaping_local(local) => {
                SlotAccessOrigin::NonEscapingLocal(local, u64::from(byte_offset))
            }
            FrameStorageSlotId::Outgoing(out) if !self.is_globally_escaped_outgoing(out) => {
                let esc = self.outgoing_escape_idx.get(&out).copied().unwrap_or(0);
                if before_index < esc {
                    SlotAccessOrigin::PreCallOutgoing(out, u64::from(byte_offset))
                } else {
                    return None;
                }
            }
            FrameStorageSlotId::Local(_)
            | FrameStorageSlotId::Outgoing(_)
            | FrameStorageSlotId::ActivationBase
            | FrameStorageSlotId::Incoming { .. } => return None,
        };
        Some((origin, width))
    }

    /// Returns `true` only when `mid` is provably memory-disjoint from an access
    /// `(base, off, width)` at or before `before_idx`.
    fn is_disjoint_from_ptr_access(
        &self,
        mid: &SelectedInstruction,
        base: VirtualRegisterId,
        byte_offset: u32,
        width: u32,
        before_index: usize,
    ) -> bool {
        let target_slot = self.slot_origin_at(base, byte_offset, before_index);
        if matches!(target_slot, SlotOriginLookup::Overflow) {
            return false;
        }
        let off_u64 = u64::from(byte_offset);
        let width_u64 = u64::from(width);

        // Case 1: `mid` is a direct frame slot access (`Load*Frame`/`Store*Frame`/`Store64`).
        if let Some((mid_origin, mid_width)) = self.direct_frame_origin(mid, before_index) {
            return match (mid_origin, target_slot) {
                (
                    SlotAccessOrigin::NonEscapingLocal(l1, o1),
                    SlotOriginLookup::Known(SlotAccessOrigin::NonEscapingLocal(l2, o2)),
                ) => l1 != l2 || intervals_disjoint(o1, mid_width, o2, width_u64),
                (
                    SlotAccessOrigin::PreCallOutgoing(o1_slot, o1),
                    SlotOriginLookup::Known(SlotAccessOrigin::PreCallOutgoing(o2_slot, o2)),
                ) => o1_slot != o2_slot || intervals_disjoint(o1, mid_width, o2, width_u64),
                // A non-escaping local or pre-call outgoing slot is disjoint from any
                // access whose base pointer is not derived from that same slot.
                (_, SlotOriginLookup::Overflow) => false,
                (
                    SlotAccessOrigin::NonEscapingLocal(_, _),
                    SlotOriginLookup::None
                    | SlotOriginLookup::Known(SlotAccessOrigin::PreCallOutgoing(_, _)),
                )
                | (
                    SlotAccessOrigin::PreCallOutgoing(_, _),
                    SlotOriginLookup::None
                    | SlotOriginLookup::Known(SlotAccessOrigin::NonEscapingLocal(_, _)),
                ) => true,
            };
        }

        // Case 2: `mid` is a pointer-based load/store with known offset and byte width.
        if let Some((_, mid_off, mid_width)) = mid.kind.pointer_access()
            && !mid.operands.is_empty()
        {
            let mid_base = mid.operands[0].virtual_register;
            let mid_width_u64 = mid_width as u64;
            if mid_base == base
                && intervals_disjoint(u64::from(mid_off), mid_width_u64, off_u64, width_u64)
            {
                return true;
            }
            let mid_slot = self.slot_origin_at(mid_base, mid_off, before_index);
            return match (mid_slot, target_slot) {
                (SlotOriginLookup::Overflow, _) | (_, SlotOriginLookup::Overflow) => false,
                (
                    SlotOriginLookup::Known(SlotAccessOrigin::NonEscapingLocal(l1, o1)),
                    SlotOriginLookup::Known(SlotAccessOrigin::NonEscapingLocal(l2, o2)),
                ) => l1 != l2 || intervals_disjoint(o1, mid_width_u64, o2, width_u64),
                (
                    SlotOriginLookup::Known(SlotAccessOrigin::PreCallOutgoing(s1, o1)),
                    SlotOriginLookup::Known(SlotAccessOrigin::PreCallOutgoing(s2, o2)),
                ) => s1 != s2 || intervals_disjoint(o1, mid_width_u64, o2, width_u64),
                // One side is a provably non-escaping local or pre-call outgoing slot and
                // the other side is not derived from it: provably disjoint.
                (SlotOriginLookup::Known(_), SlotOriginLookup::None)
                | (SlotOriginLookup::None, SlotOriginLookup::Known(_)) => true,
                (SlotOriginLookup::Known(_), SlotOriginLookup::Known(_)) => true,
                (SlotOriginLookup::None, SlotOriginLookup::None) => false,
            };
        }

        // Base-only ZMM transfers (including materialized scaled addresses)
        // are handled above by pointer_access with their full 64-byte extent.
        // Case 3: `mid` is an indexed pointer load/store (e.g. `Load64Indexed`), whose base
        // is not derived from a non-escaping slot. If our target access IS a non-escaping
        // local or pre-call outgoing slot and `mid` does not read any pointer into that slot,
        // they are disjoint.
        matches!(target_slot, SlotOriginLookup::Known(_))
            && matches!(
                mid.kind,
                SelectedInstructionKind::Load8Indexed
                    | SelectedInstructionKind::Load16Indexed
                    | SelectedInstructionKind::Load32Indexed
                    | SelectedInstructionKind::Load64Indexed
                    | SelectedInstructionKind::LoadIndexed { .. }
                    | SelectedInstructionKind::StoreIndexed { .. }
                    | SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
                    | SelectedInstructionKind::PackedStore32Indexed
                    | SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { .. }
                    | SelectedInstructionKind::PackedLoad128Indexed { .. }
                    | SelectedInstructionKind::PackedStore128Indexed { .. }
                    | SelectedInstructionKind::PackedLoad256Indexed { .. }
                    | SelectedInstructionKind::PackedStore256Indexed { .. }
                    | SelectedInstructionKind::PackedStore64Indexed { .. }
            )
            && !mid.operands.is_empty()
            && matches!(
                self.slot_origin_at(mid.operands[0].virtual_register, 0, before_index),
                SlotOriginLookup::None
            )
    }
}

fn collect_multi_def_stamp(function: &SelectedFunction) -> StampSet {
    let mut seen = StampSet::new();
    let mut multi = StampSet::new();
    seen.prepare_len(function.virtual_registers.len());
    multi.prepare_len(function.virtual_registers.len());
    for virtual_register in &function.virtual_registers {
        if virtual_register.origin.is_entry_defined() || virtual_register.entry_fixed_view.is_some()
        {
            seen.insert(virtual_register.id.0);
        }
    }
    for block in &function.blocks {
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            for operand in &inst.operands {
                if operand.access.writes() && !seen.insert(operand.virtual_register.0) {
                    multi.insert(operand.virtual_register.0);
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                    && !seen.insert(reg.0)
                {
                    multi.insert(reg.0);
                }
            });
        }
    }
    multi
}

fn collect_global_non_escaping_local_ptrs(
    function: &SelectedFunction,
    non_escaping_locals: &mut Vec<LocalStorageSlotId>,
    multi_def: &StampSet,
) -> StampMap<(LocalStorageSlotId, u64)> {
    let mut map = StampMap::new();
    if non_escaping_locals.is_empty() {
        return map;
    }
    map.prepare_len(function.virtual_registers.len());
    let mut roots: Vec<VirtualRegisterId> = Vec::new();
    let mut edges: Vec<(VirtualRegisterId, VirtualRegisterId, u64)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            // Global local-pointer collection tracks only FrameAddress/CopyI64/AddressOffset.
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: packed_slot,
                    byte_offset,
                } if let FrameStorageSlotId::Local(local) = packed_slot.expand()
                    && inst.operands.len() == 1
                    && non_escaping_locals.binary_search(&local).is_ok() =>
                {
                    let destination = inst.operands[0].virtual_register;
                    if !multi_def.contains(destination.0) && !map.contains_key(destination.0) {
                        map.insert(destination.0, (local, u64::from(byte_offset)));
                        roots.push(destination);
                    }
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if !multi_def.contains(destination.0) && !multi_def.contains(source.0) {
                        edges.push((source, destination, 0));
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if !multi_def.contains(destination.0) && !multi_def.contains(source.0) {
                        edges.push((source, destination, u64::from(byte_offset)));
                    }
                }
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
                | selected_instructions::selected_instruction_family!(packed_memory)
                | selected_instructions::selected_instruction_family!(packed_float)
                | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
                | selected_instructions::selected_instruction_family!(packed_shifts)
                | selected_instructions::selected_instruction_family!(packed_width_changes)
                | selected_instructions::selected_instruction_family!(packed_permutation)
                | selected_instructions::selected_instruction_family!(packed_bitwise)
                | selected_instructions::selected_instruction_family!(packed_register)
                | selected_instructions::selected_instruction_family!(scalar_float)
                | selected_instructions::selected_instruction_family!(system)
                | selected_instructions::selected_instruction_family!(byte_sequence)
                | selected_instructions::selected_instruction_family!(frame_access)
                | selected_instructions::selected_instruction_family!(memory)
                | selected_instructions::selected_instruction_family!(branch)
                | selected_instructions::selected_instruction_family!(call_return)
                | selected_instructions::selected_instruction_family!(comparison)
                | selected_instructions::selected_instruction_family!(bit_count)
                | selected_instructions::selected_instruction_family!(shift)
                | selected_instructions::selected_instruction_family!(extension)
                | selected_instructions::selected_instruction_family!(bitwise)
                | selected_instructions::selected_instruction_family!(division)
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
            }
        }
    }
    let overflowed = propagate_local_slot_ptr_edges_worklist(roots, &mut edges, &mut map);
    if !overflowed.is_empty() {
        non_escaping_locals.retain(|slot| overflowed.binary_search(slot).is_err());
    }
    map
}

fn propagate_local_slot_ptr_edges_worklist(
    mut worklist: Vec<VirtualRegisterId>,
    edges: &mut [(VirtualRegisterId, VirtualRegisterId, u64)],
    map: &mut StampMap<(LocalStorageSlotId, u64)>,
) -> Vec<LocalStorageSlotId> {
    let mut overflowed = Vec::new();
    if worklist.is_empty() || edges.is_empty() {
        return overflowed;
    }
    if !edges.is_sorted_by_key(|edge| edge.0.0) {
        edges.sort_by_key(|edge| edge.0.0);
    }
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let source_vreg = worklist[head_index];
        head_index += 1;
        let Some(&(local, base_offset)) = map.get(source_vreg.0) else {
            continue;
        };
        let start_edge = edges.partition_point(|edge| edge.0.0 < source_vreg.0);
        for &(edge_src, dst_vreg, delta) in &edges[start_edge..] {
            if edge_src != source_vreg {
                break;
            }
            if !map.contains_key(dst_vreg.0) {
                if let Some(sum) = base_offset.checked_add(delta) {
                    map.insert(dst_vreg.0, (local, sum));
                    worklist.push(dst_vreg);
                } else {
                    overflowed.push(local);
                }
            }
        }
    }
    if !overflowed.is_sorted() {
        overflowed.sort_unstable();
    }
    overflowed.dedup();
    overflowed
}

fn remap_vreg_origin_instruction(
    origin: &mut VirtualRegisterOrigin,
    from: SelectedInstructionId,
    to: SelectedInstructionId,
    new_operand: Option<u16>,
) {
    match origin {
        VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        } if *instruction == from => {
            *instruction = to;
            if let Some(operand_index) = new_operand {
                *operand = operand_index;
            }
        }
        VirtualRegisterOrigin::StructuralObservation { instruction, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
        | VirtualRegisterOrigin::InstructionResult { instruction, .. }
            if *instruction == from =>
        {
            *instruction = to;
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. }
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::AbiTransport { .. }
        | VirtualRegisterOrigin::InstructionResult { .. } => {}
    }
}

/// Pair adjacent AArch64 64-bit GPR and 128-bit vector loads/stores into
/// `Load64Pair` / `Store64Pair` / `PackedLoad128Pair` / `PackedStore128Pair`
/// (`ldp` / `stp`).
pub(super) fn pair_aarch64_loads_and_stores(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> bool {
    if environment.physical().model().architecture != target::Architecture::Aarch64 {
        return false;
    }
    let load64_pair = keys
        .load64_pair
        .and_then(|key| environment.constraint(key).map(|row| (key, row)));
    let store64_pair = keys
        .store64_pair
        .and_then(|key| environment.constraint(key).map(|row| (key, row)));
    let vec_load_pair = keys
        .packed_load128_pair
        .and_then(|key| environment.constraint(key).map(|row| (key, row)));
    let vec_store_pair = keys
        .packed_store128_pair
        .and_then(|key| environment.constraint(key).map(|row| (key, row)));
    let has_load64 = load64_pair.is_some();
    let has_store64 = store64_pair.is_some();
    let has_vec_load = vec_load_pair.is_some();
    let has_vec_store = vec_store_pair.is_some();
    if !has_load64 && !has_store64 && !has_vec_load && !has_vec_store {
        return false;
    }

    // Zero-allocation early exit when no block has at least 2 pairable instructions.
    if !function.blocks.iter().any(|block| {
        block_has_two_pair_candidates(
            &block.instructions,
            has_load64,
            has_store64,
            has_vec_load,
            has_vec_store,
        )
    }) {
        return false;
    }

    // Protect NormalizedForeignCall operations (including pinned scalar-argument
    // producers), AddressLocal operations, StructuralObservation instructions,
    // and foreign-call AbiTransport registers.
    let protected_foreign_ops = super::cleanup::collect_protected_foreign_ops(function);

    let mut protected_address_ops: Vec<semantic_vocabulary::OperationId> = Vec::new();
    let mut protected_block_address_insts = StampSet::new();
    let mut has_protected_block_address_insts = false;
    if !function.calls.is_empty() {
        for ma in &function.memory_accesses {
            if !matches!(ma.role, SelectedMemoryAccessRole::AddressLocal { .. }) {
                continue;
            }
            match ma.origin {
                selected_instructions::SelectedMemoryAccessOrigin::Operation(operation) => {
                    protected_address_ops.push(operation);
                }
                selected_instructions::SelectedMemoryAccessOrigin::Block(_) => {
                    protected_block_address_insts.insert(ma.instruction.0);
                    has_protected_block_address_insts = true;
                }
                selected_instructions::SelectedMemoryAccessOrigin::Edge(_) => {}
            }
        }
    }
    if !protected_address_ops.is_sorted() {
        protected_address_ops.sort_unstable();
    }
    protected_address_ops.dedup();

    let mut protected_foreign_places: Vec<semantic_vocabulary::PlaceId> =
        if function.normalized_foreign_calls.is_empty() {
            Vec::new()
        } else {
            function
                .normalized_foreign_calls
                .iter()
                .filter_map(|call| call.call.result.structural_home().map(|home| home.place()))
                .collect()
        };
    if protected_foreign_places.len() > 1 {
        if !protected_foreign_places.is_sorted() {
            protected_foreign_places.sort_unstable();
        }
        protected_foreign_places.dedup();
    }

    let mut protected_structural_obs = StampSet::new();
    let mut has_protected_structural_obs = false;
    let mut protected_abi_vregs = StampSet::new();
    let mut has_protected_abi_vregs = false;
    let has_protected_foreign_places = !protected_foreign_places.is_empty();
    for register in &function.virtual_registers {
        match register.origin {
            VirtualRegisterOrigin::StructuralObservation { instruction, .. } => {
                protected_structural_obs.insert(instruction.0);
                has_protected_structural_obs = true;
            }
            VirtualRegisterOrigin::AbiTransport { place, .. }
                if has_protected_foreign_places
                    && protected_foreign_places.binary_search(&place).is_ok() =>
            {
                protected_abi_vregs.insert(register.id.0);
                has_protected_abi_vregs = true;
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. }
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
            | VirtualRegisterOrigin::InstructionResult { .. } => {}
        }
    }

    let is_protected = |inst: &SelectedInstruction| -> bool {
        (has_protected_structural_obs && protected_structural_obs.contains(inst.id.0))
            || (has_protected_block_address_insts
                && protected_block_address_insts.contains(inst.id.0))
            || (!protected_foreign_ops.is_empty()
                && inst
                    .provenance
                    .operations_slice()
                    .iter()
                    .any(|operation| protected_foreign_ops.binary_search(operation).is_ok()))
            || (!protected_address_ops.is_empty()
                && inst
                    .provenance
                    .operations_slice()
                    .last()
                    .is_some_and(|operation| {
                        protected_address_ops.binary_search(operation).is_ok()
                    }))
            || (has_protected_abi_vregs
                && inst
                    .operands
                    .iter()
                    .any(|operand| protected_abi_vregs.contains(operand.virtual_register.0)))
    };

    let multi_def = collect_multi_def_stamp(function);
    let mut non_escaping_locals =
        BlockDisjointInfo::collect_non_escaping_locals(function, &multi_def);
    let globally_escaped_outgoing =
        BlockDisjointInfo::collect_globally_escaped_outgoing(function, &multi_def);
    let global_local_ptrs =
        collect_global_non_escaping_local_ptrs(function, &mut non_escaping_locals, &multi_def);
    let vreg_len = function.virtual_registers.len();

    let mut disjoint = BlockDisjointInfo::new(
        vreg_len,
        &non_escaping_locals,
        &globally_escaped_outgoing,
        &global_local_ptrs,
    );
    let mut removed: Vec<bool> = Vec::new();
    let mut origin_remaps: StampMap<(SelectedInstructionId, VirtualRegisterId, u16)> =
        StampMap::new();
    let mut has_origin_remaps = false;
    let mut mem_remaps: StampMap<(bool, SelectedInstructionId)> = StampMap::new();
    let mut has_mem_remaps = false;
    let (has_settlements, settled_blocks) = super::cleanup::collect_settled_blocks(function);
    let mut changed = false;

    for block in &mut function.blocks {
        if (has_settlements && settled_blocks.contains(block.id.0))
            || !block_has_two_pair_candidates(
                &block.instructions,
                has_load64,
                has_store64,
                has_vec_load,
                has_vec_store,
            )
        {
            continue;
        }
        disjoint.reset_for_block(&block.instructions, &multi_def);

        let instruction_count = block.instructions.len();
        removed.clear();
        removed.resize(instruction_count, false);
        let mut block_changed = false;

        let mut i1 = 0;
        while i1 < instruction_count {
            if removed[i1] || is_protected(&block.instructions[i1]) {
                i1 += 1;
                continue;
            }
            let Some(c1) = classify_candidate(&block.instructions[i1]) else {
                i1 += 1;
                continue;
            };
            let pair_target = match c1.kind {
                PairKind::Load64 => load64_pair,
                PairKind::Store64 => store64_pair,
                PairKind::PackedLoad128 => vec_load_pair,
                PairKind::PackedStore128 | PairKind::PackedStore128Streaming => vec_store_pair,
            };
            let Some((pair_key, pair_row)) = pair_target else {
                i1 += 1;
                continue;
            };
            // A load that overwrites its own base pointer cannot share that base with a later load.
            if c1.kind.is_load() && c1.val_or_dst == c1.base {
                i1 += 1;
                continue;
            }

            let stride = c1.kind.stride();
            let max_off = c1.kind.max_offset();
            let limit = instruction_count.min(i1 + 1 + MAX_PAIR_WINDOW);

            let mut paired_i2: Option<(usize, u32, VirtualRegisterId, VirtualRegisterId, bool)> =
                None;

            for i2 in (i1 + 1)..limit {
                if removed[i2] {
                    continue;
                }
                if !is_protected(&block.instructions[i2])
                    && let Some(c2) = classify_candidate(&block.instructions[i2])
                    && c2.kind == c1.kind
                    && c2.base == c1.base
                {
                    let adjacent = if c1.byte_offset.checked_add(stride) == Some(c2.byte_offset) {
                        Some((c1.byte_offset, c1.val_or_dst, c2.val_or_dst, true))
                    } else if c2.byte_offset.checked_add(stride) == Some(c1.byte_offset) {
                        Some((c2.byte_offset, c2.val_or_dst, c1.val_or_dst, false))
                    } else {
                        None
                    };
                    if let Some((low_off, rt1, rt2, first_is_low)) = adjacent
                        && low_off.is_multiple_of(stride)
                        && low_off <= max_off
                        && (!c1.kind.is_load() || rt1 != rt2)
                    {
                        let moved_has_work = if c1.kind.is_load() {
                            !block.instructions[i2].provenance.work_slice().is_empty()
                        } else {
                            !block.instructions[i1].provenance.work_slice().is_empty()
                        };
                        // Verify all intervening surviving instructions between i1 and i2.
                        let mut safe = true;
                        for between_index in (i1 + 1)..i2 {
                            if removed[between_index] {
                                continue;
                            }
                            let mid = &block.instructions[between_index];
                            let eff = mid.kind.effect();
                            if eff.call_or_barrier
                                || eff.may_trap
                                || inst_writes_vreg(mid, c1.base)
                                || (moved_has_work && mid.provenance.has_any_obligations())
                            {
                                safe = false;
                                break;
                            }
                            if c1.kind.is_load() {
                                // Hoisting i2 up to i1: mid must not read or write c2.val_or_dst,
                                // and any write in mid must be provably disjoint from c2.
                                if inst_touches_vreg(mid, c2.val_or_dst) {
                                    safe = false;
                                    break;
                                }
                                if mid.kind.may_write_memory()
                                    && !disjoint.is_disjoint_from_ptr_access(
                                        mid,
                                        c2.base,
                                        c2.byte_offset,
                                        stride,
                                        i2,
                                    )
                                {
                                    safe = false;
                                    break;
                                }
                            } else {
                                // Sinking i1 down to i2: mid must not overwrite c1.val_or_dst,
                                // and any read or write in mid must be provably disjoint from c1.
                                if inst_writes_vreg(mid, c1.val_or_dst) {
                                    safe = false;
                                    break;
                                }
                                if mid.kind.memory_effect()
                                    != selected_instructions::MemoryEffect::None
                                    && !disjoint.is_disjoint_from_ptr_access(
                                        mid,
                                        c1.base,
                                        c1.byte_offset,
                                        stride,
                                        i2,
                                    )
                                {
                                    safe = false;
                                    break;
                                }
                            }
                        }
                        if safe {
                            let (surviving_prov, moved_prov) = if c1.kind.is_load() {
                                (
                                    &block.instructions[i1].provenance,
                                    &block.instructions[i2].provenance,
                                )
                            } else {
                                (
                                    &block.instructions[i2].provenance,
                                    &block.instructions[i1].provenance,
                                )
                            };
                            let mut trial_prov = surviving_prov.clone();
                            merge_provenance_into(&mut trial_prov, moved_prov.clone());
                            if !trial_prov.work_settles_only_claimed_sites() {
                                safe = false;
                            }
                        }
                        if safe {
                            paired_i2 = Some((i2, low_off, rt1, rt2, first_is_low));
                            break;
                        }
                    }
                }

                // Stop scanning past barriers, traps, or redefinitions of base/v1.
                let mid = &block.instructions[i2];
                let eff = mid.kind.effect();
                if eff.call_or_barrier || eff.may_trap || inst_writes_vreg(mid, c1.base) {
                    break;
                }
                if !c1.kind.is_load() && inst_writes_vreg(mid, c1.val_or_dst) {
                    break;
                }
                if !c1.kind.is_load()
                    && mid.kind.memory_effect() != selected_instructions::MemoryEffect::None
                    && !disjoint.is_disjoint_from_ptr_access(
                        mid,
                        c1.base,
                        c1.byte_offset,
                        stride,
                        i2,
                    )
                {
                    break;
                }
            }

            if let Some((i2, low_off, rt1, rt2, first_is_low)) = paired_i2 {
                let new_kind = match c1.kind {
                    PairKind::Load64 => SelectedInstructionKind::Load64Pair {
                        byte_offset: low_off,
                    },
                    PairKind::Store64 => SelectedInstructionKind::Store64Pair {
                        byte_offset: low_off,
                    },
                    PairKind::PackedLoad128 => SelectedInstructionKind::PackedLoad128Pair {
                        byte_offset: low_off,
                    },
                    PairKind::PackedStore128 => SelectedInstructionKind::PackedStore128Pair {
                        byte_offset: low_off,
                        streaming: false,
                    },
                    PairKind::PackedStore128Streaming => {
                        SelectedInstructionKind::PackedStore128Pair {
                            byte_offset: low_off,
                            streaming: true,
                        }
                    }
                };
                if c1.kind.is_load() {
                    // Place Load*Pair at i1 and delete i2.
                    let surviving_id = block.instructions[i1].id;
                    let surviving_vreg = block.instructions[i1].operands[1].virtual_register;
                    let deleted_id = block.instructions[i2].id;
                    let deleted_prov = std::mem::take(&mut block.instructions[i2].provenance);
                    let deleted_vreg = block.instructions[i2].operands[1].virtual_register;
                    let deleted_new_op = if first_is_low { 2 } else { 1 };

                    merge_provenance_into(&mut block.instructions[i1].provenance, deleted_prov);
                    block.instructions[i1].kind = new_kind;
                    block.instructions[i1].constraint = pair_key;
                    block.instructions[i1].operands =
                        make_operands(pair_row, &[c1.base, rt1, rt2]).into();
                    block.instructions[i1].implicit_uses =
                        (pair_row.implicit_uses.as_slice()).into();
                    block.instructions[i1].implicit_defs =
                        (pair_row.implicit_defs.as_slice()).into();
                    block.instructions[i1].clobbers = (pair_row.clobbers.as_slice()).into();
                    removed[i2] = true;

                    if !first_is_low {
                        origin_remaps.insert(surviving_id.0, (surviving_id, surviving_vreg, 2));
                    }
                    origin_remaps
                        .insert(deleted_id.0, (surviving_id, deleted_vreg, deleted_new_op));
                    has_origin_remaps = true;
                    mem_remaps.insert(deleted_id.0, (true, surviving_id));
                    has_mem_remaps = true;
                } else {
                    // Place Store*Pair at i2 and delete i1.
                    let deleted_id = block.instructions[i1].id;
                    let surviving_id = block.instructions[i2].id;
                    let deleted_prov = std::mem::take(&mut block.instructions[i1].provenance);
                    let deleted_vreg = block.instructions[i1].operands[1].virtual_register;
                    let deleted_new_op = if first_is_low { 1 } else { 2 };

                    merge_provenance_into(&mut block.instructions[i2].provenance, deleted_prov);
                    block.instructions[i2].kind = new_kind;
                    block.instructions[i2].constraint = pair_key;
                    block.instructions[i2].operands =
                        make_operands(pair_row, &[c1.base, rt1, rt2]).into();
                    block.instructions[i2].implicit_uses =
                        (pair_row.implicit_uses.as_slice()).into();
                    block.instructions[i2].implicit_defs =
                        (pair_row.implicit_defs.as_slice()).into();
                    block.instructions[i2].clobbers = (pair_row.clobbers.as_slice()).into();
                    removed[i1] = true;

                    origin_remaps
                        .insert(deleted_id.0, (surviving_id, deleted_vreg, deleted_new_op));
                    has_origin_remaps = true;
                    mem_remaps.insert(deleted_id.0, (false, surviving_id));
                    has_mem_remaps = true;
                }
                block_changed = true;
                changed = true;
            }
            i1 += 1;
        }

        if block_changed {
            let mut keep_index = 0usize;
            block.instructions.retain(|_| {
                let keep = !removed[keep_index];
                keep_index += 1;
                keep
            });
        }
    }

    if has_origin_remaps {
        for vreg in &mut function.virtual_registers {
            if let Some(origin_inst) = vreg.origin.origin_instruction()
                && let Some(&(to_id, moved_vreg, new_op)) = origin_remaps.get(origin_inst.0)
            {
                let op_override = (vreg.id == moved_vreg).then_some(new_op);
                remap_vreg_origin_instruction(&mut vreg.origin, origin_inst, to_id, op_override);
            }
        }
    }

    if has_mem_remaps {
        for access in &mut function.memory_accesses {
            let Some(&(target_is_read, surviving_id)) = mem_remaps.get(access.instruction.0) else {
                continue;
            };
            let is_write = matches!(
                access.role,
                SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::WriteBacking
                    | SelectedMemoryAccessRole::WriteBackingSpan
                    | SelectedMemoryAccessRole::WriteLocal { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::WriteByteSpan { .. }
                    | SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
            );
            if target_is_read != is_write {
                access.instruction = surviving_id;
            }
        }
    }

    changed
}

#[cfg(test)]
mod local_ptr_worklist_tests {
    use super::*;

    #[test]
    fn local_ptr_worklist_propagates_deep_reverse_chains_and_guards_overflow() {
        let slot = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(2).unwrap(),
        };
        let mut map: StampMap<(LocalStorageSlotId, u64)> = StampMap::new();
        map.insert(0, (slot, 8));
        // 5-hop reverse-ordered chain 0 -> 1 -> 2 -> 3 -> 4 -> 5 plus overflow edge 5 -> 6.
        let mut edges = vec![
            (VirtualRegisterId(4), VirtualRegisterId(5), 16u64),
            (VirtualRegisterId(3), VirtualRegisterId(4), 0u64),
            (VirtualRegisterId(2), VirtualRegisterId(3), 8u64),
            (VirtualRegisterId(1), VirtualRegisterId(2), 8u64),
            (VirtualRegisterId(0), VirtualRegisterId(1), 0u64),
            (VirtualRegisterId(5), VirtualRegisterId(6), u64::MAX),
        ];
        let overflowed = propagate_local_slot_ptr_edges_worklist(
            vec![VirtualRegisterId(0)],
            &mut edges,
            &mut map,
        );
        assert_eq!(map.get(1), Some(&(slot, 8)));
        assert_eq!(map.get(2), Some(&(slot, 16)));
        assert_eq!(map.get(3), Some(&(slot, 24)));
        assert_eq!(map.get(4), Some(&(slot, 24)));
        assert_eq!(map.get(5), Some(&(slot, 40)));
        assert_eq!(map.get(6), None);
        assert_eq!(overflowed, vec![slot]);
    }

    #[test]
    fn pair_memory_guards_inlined_obligations_work_barriers_and_outgoing_multi_def_escapes() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_arm64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let integer_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let load_key = keys.load64.unwrap();
        let store_key = keys.store.unwrap();
        let frame_key = keys.frame_address.unwrap();
        let mk_op = |operand, reg, access| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg),
            access,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id, kind, constraint, operands, provenance| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance,
        };
        let entry_vreg = |id: u32| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr,
            scalar_type: integer_type,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: semantic_vocabulary::ValueId::new(u64::from(id) + 1).unwrap(),
                parameter_index: id as usize,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let scratch_vreg = |id: u32, inst: u32, operand: u16| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr,
            scalar_type: integer_type,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(inst),
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let build_func = |insts, vregs, outgoing| SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                payloads: Default::default(),
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: outgoing,
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                structural_block_parameters: vec![],
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: insts,
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        99,
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        vec![].into(),
                        SelectedInstructionProvenance::default(),
                    ),
                    psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                },
            }]),
        };

        // Positive twin: clean adjacent Load64(0) + Load64(8) pair into Load64Pair(0).
        {
            let mut func = build_func(
                vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        load_key,
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 1, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        SelectedInstructionProvenance::default(),
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::Load64 { byte_offset: 8 },
                        load_key,
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 2, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        SelectedInstructionProvenance::default(),
                    ),
                ],
                vec![entry_vreg(0), scratch_vreg(1, 1, 1), scratch_vreg(2, 2, 1)],
                vec![],
            );
            assert!(pair_aarch64_loads_and_stores(&mut func, &env, &keys));
            assert_eq!(func.blocks[0].instructions.len(), 1);
            assert!(matches!(
                func.blocks[0].instructions[0].kind,
                SelectedInstructionKind::Load64Pair { byte_offset: 0 }
            ));
        }

        // Negative twin 1: Load64(8) carrying inlined_obligations must not pair.
        {
            let mut inlined_prov = SelectedInstructionProvenance::default();
            inlined_prov.push_inlined_obligation(
                semantic_vocabulary::MachineId::new(2).unwrap(),
                semantic_vocabulary::ObligationId::new(1).unwrap(),
            );
            let mut func = build_func(
                vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        load_key,
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 1, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        SelectedInstructionProvenance::default(),
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::Load64 { byte_offset: 8 },
                        load_key,
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 2, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        inlined_prov,
                    ),
                ],
                vec![entry_vreg(0), scratch_vreg(1, 1, 1), scratch_vreg(2, 2, 1)],
                vec![],
            );
            assert!(
                !pair_aarch64_loads_and_stores(&mut func, &env, &keys),
                "Load64 carrying inlined_obligations must not be paired"
            );
        }

        // Negative twin 2: hoisting Load64(8) work across an intervening inlined_obligations barrier.
        {
            let op_id = semantic_vocabulary::OperationId::new(1).unwrap();
            let mut work_prov = SelectedInstructionProvenance::default();
            work_prov.extend_operations([op_id]);
            work_prov.push_work(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                units: 1,
            });
            let mut barrier_prov = SelectedInstructionProvenance::default();
            barrier_prov.push_inlined_obligation(
                semantic_vocabulary::MachineId::new(2).unwrap(),
                semantic_vocabulary::ObligationId::new(1).unwrap(),
            );
            let mut func = build_func(
                vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        load_key,
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 1, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        SelectedInstructionProvenance::default(),
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::CopyI64,
                        keys.copy_i64,
                        vec![
                            mk_op(0, 3, RegisterOperandAccess::Use),
                            mk_op(1, 4, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        barrier_prov,
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::Load64 { byte_offset: 8 },
                        load_key,
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 2, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        work_prov,
                    ),
                ],
                vec![
                    entry_vreg(0),
                    entry_vreg(3),
                    scratch_vreg(1, 1, 1),
                    scratch_vreg(2, 2, 1),
                    scratch_vreg(4, 3, 1),
                ],
                vec![],
            );
            assert!(
                !pair_aarch64_loads_and_stores(&mut func, &env, &keys),
                "must not hoist provenance.work across an intervening inlined_obligations barrier"
            );
        }

        // Negative twin 3: Outgoing slot pointer copied into a multi-def alias and read between stores.
        {
            let out_slot = selected_instructions::OutgoingArgumentSlotId {
                invocation_site: semantic_vocabulary::InvocationSite::Operation(
                    semantic_vocabulary::OperationId::new(1).unwrap(),
                ),
                argument_index: 0,
                role: selected_instructions::OutgoingArgumentSlotRole::Argument,
            };
            let mut func = build_func(
                vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Outgoing(out_slot).into(),
                            byte_offset: 0,
                        },
                        frame_key,
                        vec![mk_op(0, 10, RegisterOperandAccess::Def)].into(),
                        SelectedInstructionProvenance::default(),
                    ),
                    // Copy Outgoing pointer into multi-def vreg 11 (defined twice).
                    mk_inst(
                        2,
                        SelectedInstructionKind::CopyI64,
                        keys.copy_i64,
                        vec![
                            mk_op(0, 10, RegisterOperandAccess::Use),
                            mk_op(1, 11, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        SelectedInstructionProvenance::default(),
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::CopyI64,
                        keys.copy_i64,
                        vec![
                            mk_op(0, 10, RegisterOperandAccess::Use),
                            mk_op(1, 11, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        SelectedInstructionProvenance::default(),
                    ),
                    mk_inst(
                        4,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        store_key,
                        vec![
                            mk_op(0, 10, RegisterOperandAccess::Use),
                            mk_op(1, 0, RegisterOperandAccess::Use),
                        ]
                        .into(),
                        SelectedInstructionProvenance::default(),
                    ),
                    // Intervening Load64 through the multi-def alias reads byte 0 written above!
                    mk_inst(
                        5,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        load_key,
                        vec![
                            mk_op(0, 11, RegisterOperandAccess::Use),
                            mk_op(1, 12, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        SelectedInstructionProvenance::default(),
                    ),
                    mk_inst(
                        6,
                        SelectedInstructionKind::Store {
                            byte_offset: 8,
                            byte_size: 8,
                        },
                        store_key,
                        vec![
                            mk_op(0, 10, RegisterOperandAccess::Use),
                            mk_op(1, 1, RegisterOperandAccess::Use),
                        ]
                        .into(),
                        SelectedInstructionProvenance::default(),
                    ),
                ],
                vec![
                    entry_vreg(0),
                    entry_vreg(1),
                    scratch_vreg(10, 1, 0),
                    scratch_vreg(11, 2, 1),
                    scratch_vreg(12, 5, 1),
                ],
                vec![selected_instructions::SelectedOutgoingArgumentSlot {
                    id: out_slot,
                    byte_size: 16,
                    alignment: 8,
                    abi_stack_byte_offset: 0,
                }],
            );
            assert!(
                !pair_aarch64_loads_and_stores(&mut func, &env, &keys),
                "must not sink Store(0) past a load through a multi-def Outgoing pointer alias"
            );
        }

        // Negative twin 4: cross-block Outgoing slot pointer alias must block pairing across Load64.
        {
            let out_slot = selected_instructions::OutgoingArgumentSlotId {
                invocation_site: semantic_vocabulary::InvocationSite::Operation(
                    semantic_vocabulary::OperationId::new(2).unwrap(),
                ),
                argument_index: 0,
                role: selected_instructions::OutgoingArgumentSlotRole::Argument,
            };
            let mut func = SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    payloads: Default::default(),
                    machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![selected_instructions::SelectedOutgoingArgumentSlot {
                        id: out_slot,
                        byte_size: 16,
                        alignment: 8,
                        abi_stack_byte_offset: 0,
                    }],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        entry_vreg(0),
                        entry_vreg(1),
                        scratch_vreg(10, 1, 0),
                        scratch_vreg(11, 2, 0),
                        scratch_vreg(12, 4, 1),
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(
                            semantic_vocabulary::BlockId::new(1).unwrap(),
                        ),
                        instructions: vec![mk_inst(
                            1,
                            SelectedInstructionKind::FrameAddress {
                                slot: FrameStorageSlotId::Outgoing(out_slot).into(),
                                byte_offset: 0,
                            },
                            frame_key,
                            vec![mk_op(0, 10, RegisterOperandAccess::Def)].into(),
                            SelectedInstructionProvenance::default(),
                        )],
                        terminator: SelectedTerminator::Jump {
                            instruction: mk_inst(
                                98,
                                SelectedInstructionKind::Jump,
                                keys.jump,
                                vec![].into(),
                                SelectedInstructionProvenance::default(),
                            ),
                            successor: selected_instructions::SelectedSuccessor {
                                role: selected_instructions::SelectedSuccessorRole::Semantic,
                                psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                                block: SelectedBlockId(1),
                                source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                                bindings: vec![],
                                structural_bindings: vec![],
                                structural_case: None,
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(
                            semantic_vocabulary::BlockId::new(2).unwrap(),
                        ),
                        instructions: vec![
                            mk_inst(
                                2,
                                SelectedInstructionKind::FrameAddress {
                                    slot: FrameStorageSlotId::Outgoing(out_slot).into(),
                                    byte_offset: 0,
                                },
                                frame_key,
                                vec![mk_op(0, 11, RegisterOperandAccess::Def)].into(),
                                SelectedInstructionProvenance::default(),
                            ),
                            mk_inst(
                                3,
                                SelectedInstructionKind::Store {
                                    byte_offset: 0,
                                    byte_size: 8,
                                },
                                store_key,
                                vec![
                                    mk_op(0, 11, RegisterOperandAccess::Use),
                                    mk_op(1, 0, RegisterOperandAccess::Use),
                                ]
                                .into(),
                                SelectedInstructionProvenance::default(),
                            ),
                            // Intervening load through the predecessor block's Outgoing alias.
                            mk_inst(
                                4,
                                SelectedInstructionKind::Load64 { byte_offset: 0 },
                                load_key,
                                vec![
                                    mk_op(0, 10, RegisterOperandAccess::Use),
                                    mk_op(1, 12, RegisterOperandAccess::Def),
                                ]
                                .into(),
                                SelectedInstructionProvenance::default(),
                            ),
                            mk_inst(
                                5,
                                SelectedInstructionKind::Store {
                                    byte_offset: 8,
                                    byte_size: 8,
                                },
                                store_key,
                                vec![
                                    mk_op(0, 11, RegisterOperandAccess::Use),
                                    mk_op(1, 1, RegisterOperandAccess::Use),
                                ]
                                .into(),
                                SelectedInstructionProvenance::default(),
                            ),
                        ],
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                99,
                                SelectedInstructionKind::ReturnUnit,
                                keys.return_unit,
                                vec![].into(),
                                SelectedInstructionProvenance::default(),
                            ),
                            psi_return_edge: semantic_vocabulary::EdgeId::new(2).unwrap(),
                        },
                    },
                ]),
            };
            assert!(
                !pair_aarch64_loads_and_stores(&mut func, &env, &keys),
                "must not sink Store(0) past a load through a cross-block Outgoing pointer alias"
            );
        }

        // Negative twin 5: early-clobber load candidate must not pair.
        {
            let mut ec_op = mk_op(1, 1, RegisterOperandAccess::Def);
            ec_op.early_clobber = true;
            let mut func = build_func(
                vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        load_key,
                        vec![mk_op(0, 0, RegisterOperandAccess::Use), ec_op].into(),
                        SelectedInstructionProvenance::default(),
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::Load64 { byte_offset: 8 },
                        load_key,
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 2, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        SelectedInstructionProvenance::default(),
                    ),
                ],
                vec![entry_vreg(0), scratch_vreg(1, 1, 1), scratch_vreg(2, 2, 1)],
                vec![],
            );
            assert!(
                !pair_aarch64_loads_and_stores(&mut func, &env, &keys),
                "must not pair Load64 carrying an early_clobber operand"
            );
        }

        // Negative twin 6: u64 offset overflow in slot_origin_at must fail closed (never disjoint).
        {
            let local_slot = LocalStorageSlotId::Boundary {
                operation: semantic_vocabulary::OperationId::new(5).unwrap(),
            };
            let non_escaping = [local_slot];
            let mut global_ptrs: StampMap<(LocalStorageSlotId, u64)> = StampMap::new();
            global_ptrs.insert(0, (local_slot, 0));
            global_ptrs.insert(1, (local_slot, u64::MAX - 4));
            let disjoint = BlockDisjointInfo::new(4, &non_escaping, &[], &global_ptrs);
            let mid_load = mk_inst(
                10,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                load_key,
                vec![
                    mk_op(0, 1, RegisterOperandAccess::Use),
                    mk_op(1, 2, RegisterOperandAccess::Def),
                ]
                .into(),
                SelectedInstructionProvenance::default(),
            );
            assert!(
                !disjoint.is_disjoint_from_ptr_access(&mid_load, VirtualRegisterId(0), 0, 8, 1),
                "offset overflow on a tracked local slot must never be classified as disjoint"
            );
        }
    }
}
