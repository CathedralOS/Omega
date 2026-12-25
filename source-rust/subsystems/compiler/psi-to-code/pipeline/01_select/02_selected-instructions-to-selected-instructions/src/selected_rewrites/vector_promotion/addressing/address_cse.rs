// Splits AArch64 large `AddressOffset` instructions into a 4 KiB page base plus aligned
// scalar load/store displacement, and performs call-free same-block CSE on pure
// `AddressOffset` and `MaterializeI64` definitions.

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterOperandAccess};
use selected_instructions::compaction::{EdgeRegister, successor_registers};
use selected_instructions::{
    LocalStorageSlotId, SelectedFunction, SelectedImageAddressReference, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, VirtualRegisterId, VirtualRegisterOrigin,
    terminator_instruction, terminator_successors,
};
use semantic_vocabulary::{IntegerValue, MachineId, OperationId, PlaceId, ScalarType};

use super::cleanup::{collect_settled_blocks, merge_provenance_into};
use super::is_call_like_inst;
use super::strength_reduce::spill_register_of_memory_access;

const MAX_MAT_CSE_DISTANCE: usize = 32; // Bounded to avoid extending constant live ranges into register pressure spikes.
const MAX_ADDR_CSE_DISTANCE: usize = 64; // Bounded to keep shared page-base live ranges local.

const fn origin_instruction(origin: VirtualRegisterOrigin) -> Option<SelectedInstructionId> {
    match origin {
        VirtualRegisterOrigin::InstructionScratch { instruction, .. }
        | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => Some(instruction),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => None,
    }
}

#[derive(Default)]
struct ProtectedSets {
    foreign_ops: Vec<semantic_vocabulary::OperationId>,
    structural_obs_insts: Vec<SelectedInstructionId>,
    abi_transport_vregs: Vec<VirtualRegisterId>,
    protected_foreign_places: Vec<semantic_vocabulary::PlaceId>,
    def_counts: Vec<u8>,
    has_block_entry_def: Vec<bool>,
    max_vreg: usize,
}

impl ProtectedSets {
    #[inline]
    fn is_multi_def(&self, v: VirtualRegisterId) -> bool {
        self.def_counts
            .get(v.0 as usize)
            .copied()
            .is_none_or(|count| count > 1)
    }
}

fn collect_protected_sets_into(function: &SelectedFunction, out: &mut ProtectedSets) {
    out.foreign_ops.clear();
    if !function.normalized_foreign_calls.is_empty() {
        out.foreign_ops = super::cleanup::collect_protected_foreign_ops(function);
    }

    let max_vreg = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0 as usize)
        .max()
        .unwrap_or(0);
    out.max_vreg = max_vreg;

    let def_counts = &mut out.def_counts;
    def_counts.clear();
    def_counts.resize(max_vreg + 1, 0);
    let has_block_entry_def = &mut out.has_block_entry_def;
    has_block_entry_def.clear();
    has_block_entry_def.resize(max_vreg + 1, false);
    let structural_obs_insts = &mut out.structural_obs_insts;
    structural_obs_insts.clear();
    for r in &function.virtual_registers {
        if let VirtualRegisterOrigin::StructuralObservation { instruction, .. } = r.origin {
            structural_obs_insts.push(instruction);
        }
        if r.origin.is_entry_defined() || r.entry_fixed_view.is_some() {
            let idx = r.id.0 as usize;
            def_counts[idx] = def_counts[idx].saturating_add(1);
        } else if matches!(r.origin, VirtualRegisterOrigin::BlockParameter { .. }) {
            let idx = r.id.0 as usize;
            if !has_block_entry_def[idx] {
                has_block_entry_def[idx] = true;
                def_counts[idx] = def_counts[idx].saturating_add(1);
            }
        }
    }
    if structural_obs_insts.len() > 1 && !structural_obs_insts.is_sorted() {
        structural_obs_insts.sort_unstable();
    }
    structural_obs_insts.dedup();

    let protected_foreign_places = &mut out.protected_foreign_places;
    protected_foreign_places.clear();
    if !function.normalized_foreign_calls.is_empty() {
        protected_foreign_places.extend(
            function
                .normalized_foreign_calls
                .iter()
                .filter_map(|call| call.call.result.structural_home().map(|home| home.place())),
        );
        if protected_foreign_places.len() > 1 && !protected_foreign_places.is_sorted() {
            protected_foreign_places.sort_unstable();
        }
        protected_foreign_places.dedup();
    }

    let abi_transport_vregs = &mut out.abi_transport_vregs;
    abi_transport_vregs.clear();
    if !protected_foreign_places.is_empty() {
        for r in &function.virtual_registers {
            if let VirtualRegisterOrigin::AbiTransport { place, .. } = r.origin
                && protected_foreign_places.binary_search(&place).is_ok()
            {
                abi_transport_vregs.push(r.id);
            }
        }
        if abi_transport_vregs.len() > 1 && !abi_transport_vregs.is_sorted() {
            abi_transport_vregs.sort_unstable();
        }
        abi_transport_vregs.dedup();
    }

    for block in &function.blocks {
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let idx = op.virtual_register.0 as usize;
                    if idx >= def_counts.len() {
                        def_counts.resize(idx + 1, 0);
                    }
                    def_counts[idx] = def_counts[idx].saturating_add(1);
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    let idx = reg.0 as usize;
                    if idx >= def_counts.len() {
                        def_counts.resize(idx + 1, 0);
                    }
                    if idx >= has_block_entry_def.len() {
                        has_block_entry_def.resize(idx + 1, false);
                    }
                    if !has_block_entry_def[idx] {
                        has_block_entry_def[idx] = true;
                        def_counts[idx] = def_counts[idx].saturating_add(1);
                    }
                }
            });
        }
    }
}

#[derive(Default)]
pub(super) struct AddressCseScratch {
    protected: ProtectedSets,
    mem_access_insts: selected_instructions::scratch::StampSet,
    origin_pairs: Vec<(SelectedInstructionId, VirtualRegisterId)>,
    vreg_meta: Vec<Option<(RegisterClassId, ScalarType)>>,
    use_scope: Vec<u32>,
    source_value_table: Vec<Option<semantic_vocabulary::ValueId>>,
    used_by_exact_arithmetic: Vec<bool>,
    has_constrained_use: Vec<bool>,
    has_clobbered_constrained_use: Vec<bool>,
    seen: super::FlatMap<PureKey, (VirtualRegisterId, usize)>,
    repl_map: selected_instructions::scratch::StampMap<VirtualRegisterId>,
    delete: Vec<bool>,
}

fn is_inst_unprotected(inst: &SelectedInstruction, protected: &ProtectedSets) -> bool {
    if inst.provenance.has_any_obligations()
        || !inst.implicit_uses.is_empty()
        || !inst.implicit_defs.is_empty()
        || !inst.clobbers.is_empty()
        || (!protected.structural_obs_insts.is_empty()
            && protected
                .structural_obs_insts
                .binary_search(&inst.id)
                .is_ok())
    {
        return false;
    }
    if !protected.foreign_ops.is_empty()
        && inst
            .provenance
            .operations
            .iter()
            .any(|op| protected.foreign_ops.binary_search(op).is_ok())
    {
        return false;
    }
    let check_abi = !protected.abi_transport_vregs.is_empty();
    inst.operands.iter().all(|op| {
        op.fixed_view.is_none()
            && op.tied_to.is_none()
            && !op.early_clobber
            && (!check_abi
                || protected
                    .abi_transport_vregs
                    .binary_search(&op.virtual_register)
                    .is_err())
    })
}

const fn scalar_mem_spec(kind: SelectedInstructionKind) -> Option<(u32, u32)> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted scalar memory-op recognizer; other kinds return None.
    match kind {
        SelectedInstructionKind::Load8 { byte_offset } => Some((byte_offset, 1)),
        SelectedInstructionKind::Load16 { byte_offset } => Some((byte_offset, 2)),
        SelectedInstructionKind::Load32 { byte_offset } => Some((byte_offset, 4)),
        SelectedInstructionKind::Load64 { byte_offset } => Some((byte_offset, 8)),
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } if matches!(byte_size, 1 | 2 | 4 | 8) => Some((byte_offset, byte_size as u32)),
        _ => None,
    }
}

const fn set_scalar_mem_offset(
    kind: SelectedInstructionKind,
    new_offset: u32,
) -> SelectedInstructionKind {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted scalar memory-op offset update; unmatched kinds return unchanged.
    match kind {
        SelectedInstructionKind::Load8 { .. } => SelectedInstructionKind::Load8 {
            byte_offset: new_offset,
        },
        SelectedInstructionKind::Load16 { .. } => SelectedInstructionKind::Load16 {
            byte_offset: new_offset,
        },
        SelectedInstructionKind::Load32 { .. } => SelectedInstructionKind::Load32 {
            byte_offset: new_offset,
        },
        SelectedInstructionKind::Load64 { .. } => SelectedInstructionKind::Load64 {
            byte_offset: new_offset,
        },
        SelectedInstructionKind::Store { byte_size, .. } => SelectedInstructionKind::Store {
            byte_offset: new_offset,
            byte_size,
        },
        other => other,
    }
}

struct SplitCandidate {
    def_b: usize,
    def_i: usize,
    off1: u32,
    disqualified: bool,
    target_hi: Option<u32>,
    user_count: u32,
}

/// Splits AArch64 large `AddressOffset { byte_offset: hi + lo }` instructions
/// (`hi >= 0x1000`, `0 < lo <= 0xFFF`) in place into `AddressOffset { byte_offset: hi }`
/// paired with `[ptr, #lo]` whenever every use of the pointer is an eligible
/// scalar load/store landing in the same 4 KiB page with an aligned low offset.
pub(super) fn split_aarch64_large_address_offsets(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
) -> bool {
    use selected_instructions::scratch::StampMap;

    if environment.physical().model().architecture != target::Architecture::Aarch64 {
        return false;
    }

    // Zero-allocation fast path: skip all analysis when no large AddressOffset exists.
    let has_large_offset = function.blocks.iter().any(|block| {
        block.instructions.iter().any(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if (byte_offset & !0xFFF) > 0 && (byte_offset & 0xFFF) > 0
            )
        })
    });
    if !has_large_offset {
        return false;
    }

    let mut protected = ProtectedSets::default();
    collect_protected_sets_into(function, &mut protected);

    // Compact candidate table indexed in O(1) by `dst.0` via `StampMap`,
    // avoiding O(max_vreg) allocations and final scans when only a few offsets exist.
    let mut cand_by_vreg: StampMap<usize> = StampMap::new();
    let mut candidates: Vec<SplitCandidate> = Vec::new();
    let mut users: Vec<(usize, usize, usize, u32)> = Vec::new();

    for (b_idx, block) in function.blocks.iter().enumerate() {
        for (i_idx, inst) in block.instructions.iter().enumerate() {
            if let SelectedInstructionKind::AddressOffset { byte_offset } = inst.kind
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].virtual_register != inst.operands[1].virtual_register
                && (byte_offset & !0xFFF) > 0
                && (byte_offset & 0xFFF) > 0
                && is_inst_unprotected(inst, &protected)
            {
                let dst = inst.operands[1].virtual_register;
                if (dst.0 as usize) <= protected.max_vreg && !protected.is_multi_def(dst) {
                    let slot = candidates.len();
                    candidates.push(SplitCandidate {
                        def_b: b_idx,
                        def_i: i_idx,
                        off1: byte_offset,
                        disqualified: false,
                        target_hi: None,
                        user_count: 0,
                    });
                    cand_by_vreg.insert(dst.0, slot);
                }
            }
        }
    }

    if candidates.is_empty() {
        return false;
    }

    let disqualify =
        |by_vreg: &StampMap<usize>, cands: &mut [SplitCandidate], v: VirtualRegisterId| {
            if let Some(&slot) = by_vreg.get(v.0) {
                cands[slot].disqualified = true;
            }
        };

    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            disqualify(&cand_by_vreg, &mut candidates, register);
        }
    }
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            disqualify(&cand_by_vreg, &mut candidates, register);
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role) {
            disqualify(&cand_by_vreg, &mut candidates, register);
        }
    }

    for (b_idx, block) in function.blocks.iter().enumerate() {
        for (i_idx, inst) in block.instructions.iter().enumerate() {
            let mut mem_spec_eval: Option<Option<(u32, u32)>> = None;

            for (op_pos, op) in inst.operands.iter().enumerate() {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let v = op.virtual_register;
                let Some(&slot) = cand_by_vreg.get(v.0) else {
                    continue;
                };
                if candidates[slot].disqualified {
                    continue;
                }
                let off1 = candidates[slot].off1;
                let mem_ok = *mem_spec_eval.get_or_insert_with(|| {
                    scalar_mem_spec(inst.kind).filter(|_| {
                        inst.operands.len() == 2 && is_inst_unprotected(inst, &protected)
                    })
                });
                if op.access == RegisterOperandAccess::Use
                    && op_pos == 0
                    && let Some((off2, scale)) = mem_ok
                    && let Some(combined) = off1.checked_add(off2)
                {
                    let hi = combined & !0xFFF;
                    let lo = combined & 0xFFF;
                    if hi > 0 && (lo & (scale - 1)) == 0 {
                        let entry = &mut candidates[slot];
                        match entry.target_hi {
                            None => {
                                entry.target_hi = Some(hi);
                                entry.user_count = entry.user_count.saturating_add(1);
                                users.push((slot, b_idx, i_idx, lo));
                                continue;
                            }
                            Some(prev_hi) if prev_hi == hi => {
                                entry.user_count = entry.user_count.saturating_add(1);
                                users.push((slot, b_idx, i_idx, lo));
                                continue;
                            }
                            Some(_) => {}
                        }
                    }
                }
                candidates[slot].disqualified = true;
            }
        }

        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def) {
                disqualify(&cand_by_vreg, &mut candidates, op.virtual_register);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(
                    role,
                    EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                ) {
                    disqualify(&cand_by_vreg, &mut candidates, reg);
                }
            });
        }
    }

    let mut changed = false;
    for cand in &candidates {
        if cand.disqualified || cand.user_count == 0 {
            continue;
        }
        let Some(hi) = cand.target_hi else {
            continue;
        };
        function.blocks[cand.def_b].instructions[cand.def_i].kind =
            SelectedInstructionKind::AddressOffset { byte_offset: hi };
        changed = true;
    }
    if changed {
        for &(slot, ub, ui, lo) in &users {
            let cand = &candidates[slot];
            if cand.disqualified || cand.target_hi.is_none() {
                continue;
            }
            let inst = &mut function.blocks[ub].instructions[ui];
            inst.kind = set_scalar_mem_offset(inst.kind, lo);
        }
    }

    changed
}

const USE_SCOPE_UNUSED: u32 = u32::MAX;
const USE_SCOPE_NONLOCAL: u32 = u32::MAX - 1;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum PureKey {
    AddressOffset {
        base: VirtualRegisterId,
        byte_offset: u32,
        class: RegisterClassId,
        scalar_type: ScalarType,
    },
    MaterializeI64 {
        value: IntegerValue,
        class: RegisterClassId,
        scalar_type: ScalarType,
    },
    ImageAddress {
        owner: Option<MachineId>,
        operation: OperationId,
        place: PlaceId,
        class: RegisterClassId,
        scalar_type: ScalarType,
    },
    ImageAddressContent {
        content_id: u32,
        alignment: u8,
        class: RegisterClassId,
        scalar_type: ScalarType,
    },
}

/// Deduplicates identical pure `AddressOffset` and `MaterializeI64` definitions
/// within each call-free segment of a basic block when the duplicate result is
/// used only by instructions/terminator in that same block (never across blocks
/// or in edge bindings).
#[cfg(test)]
pub(super) fn cse_same_block_address_offsets_and_immediates(
    function: &mut SelectedFunction,
) -> bool {
    let mut scratch = AddressCseScratch::default();
    cse_same_block_address_offsets_and_immediates_with_scratch(function, None, &mut scratch)
}

#[cfg(test)]
pub(super) fn cse_same_block_address_offsets_and_immediates_with_publication(
    function: &mut SelectedFunction,
    publication: Option<&target_vocabulary::NativePublicationFacts>,
) -> bool {
    let mut scratch = AddressCseScratch::default();
    cse_same_block_address_offsets_and_immediates_with_scratch(function, publication, &mut scratch)
}

pub(super) fn cse_same_block_address_offsets_and_immediates_with_scratch(
    function: &mut SelectedFunction,
    publication: Option<&target_vocabulary::NativePublicationFacts>,
    scratch: &mut AddressCseScratch,
) -> bool {
    // Zero-allocation fast path: skip setup when no block has >= 2 pure CSE candidates.
    let has_candidate_block = function.blocks.iter().any(|block| {
        if block.instructions.len() < 2 {
            return false;
        }
        let mut pure_count = 0usize;
        for inst in &block.instructions {
            if matches!(
                inst.kind,
                SelectedInstructionKind::AddressOffset { .. }
                    | SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::ImageAddress {
                        reference: SelectedImageAddressReference::ByteLiteral { .. }
                            | SelectedImageAddressReference::InlinedByteLiteral { .. },
                    }
            ) {
                pure_count += 1;
                if pure_count >= 2 {
                    return true;
                }
            }
        }
        false
    });
    if !has_candidate_block {
        return false;
    }

    let (has_settlements, settled_blocks) = collect_settled_blocks(function);
    let protected = &mut scratch.protected;
    collect_protected_sets_into(function, protected);

    let mem_access_insts = &mut scratch.mem_access_insts;
    mem_access_insts.clear();
    let has_mem_accesses = !function.memory_accesses.is_empty();
    if has_mem_accesses {
        for access in &function.memory_accesses {
            mem_access_insts.insert(access.instruction.0);
        }
    }

    let origin_pairs = &mut scratch.origin_pairs;
    origin_pairs.clear();
    for r in &function.virtual_registers {
        if let Some(id) = origin_instruction(r.origin) {
            origin_pairs.push((id, r.id));
        }
    }
    if origin_pairs.len() > 1 && !origin_pairs.is_sorted() {
        origin_pairs.sort_unstable();
    }

    let max_vreg = protected.max_vreg;

    let vreg_meta = &mut scratch.vreg_meta;
    vreg_meta.clear();
    vreg_meta.resize(max_vreg + 1, None);
    for r in &function.virtual_registers {
        if (r.id.0 as usize) < vreg_meta.len() {
            vreg_meta[r.id.0 as usize] = Some((r.class, r.scalar_type));
        }
    }

    // Track per-vreg usage scope in one compact 4-byte-per-vreg table:
    // - `USE_SCOPE_UNUSED` = unused
    // - `b_idx as u32` (< USE_SCOPE_NONLOCAL) = used only in ordinary instruction/terminator operands of `b_idx`
    // - `USE_SCOPE_NONLOCAL` = used in multiple blocks or in a successor edge argument (ineligible)
    let use_scope = &mut scratch.use_scope;
    use_scope.clear();
    use_scope.resize(max_vreg + 1, USE_SCOPE_UNUSED);

    let record_block_use = |scope: &mut [u32], v: VirtualRegisterId, b_idx: usize| {
        let idx = v.0 as usize;
        if idx >= scope.len() {
            return;
        }
        let encoded_block = if b_idx < USE_SCOPE_NONLOCAL as usize {
            b_idx as u32
        } else {
            USE_SCOPE_NONLOCAL
        };
        scope[idx] = match scope[idx] {
            USE_SCOPE_UNUSED => encoded_block,
            prev if prev == encoded_block && encoded_block != USE_SCOPE_NONLOCAL => encoded_block,
            _ => USE_SCOPE_NONLOCAL,
        };
    };
    let mark_nonlocal = |scope: &mut [u32], v: VirtualRegisterId| {
        let idx = v.0 as usize;
        if idx < scope.len() {
            scope[idx] = USE_SCOPE_NONLOCAL;
        }
    };

    let source_value_table = &mut scratch.source_value_table;
    source_value_table.clear();
    source_value_table.resize(max_vreg + 1, None);
    for reg in &function.virtual_registers {
        let idx = reg.id.0 as usize;
        if idx < source_value_table.len() {
            source_value_table[idx] = match reg.origin {
                VirtualRegisterOrigin::EntryParameter { source_value, .. }
                | VirtualRegisterOrigin::BlockParameter { source_value, .. }
                | VirtualRegisterOrigin::InstructionResult { source_value, .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. } => {
                    Some(source_value)
                }
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::StructuralObservation { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::AbiTransport { .. } => None,
            };
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            mark_nonlocal(use_scope, register);
        }
    }
    let source_value_of = |register: VirtualRegisterId| {
        source_value_table
            .get(register.0 as usize)
            .copied()
            .flatten()
    };
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            mark_nonlocal(use_scope, register);
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role) {
            mark_nonlocal(use_scope, register);
        }
    }

    let used_by_exact_arithmetic = &mut scratch.used_by_exact_arithmetic;
    used_by_exact_arithmetic.clear();
    used_by_exact_arithmetic.resize(max_vreg + 1, false);
    let has_constrained_use = &mut scratch.has_constrained_use;
    has_constrained_use.clear();
    has_constrained_use.resize(max_vreg + 1, false);
    let has_clobbered_constrained_use = &mut scratch.has_clobbered_constrained_use;
    has_clobbered_constrained_use.clear();
    has_clobbered_constrained_use.resize(max_vreg + 1, false);
    for (b_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            let is_exact_arithmetic = matches!(
                inst.kind,
                SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::ExactSubtractI64 { .. }
                    | SelectedInstructionKind::ExactMultiplyI64 { .. }
                    | SelectedInstructionKind::ExactAddI64Immediate { .. }
                    | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
                    | SelectedInstructionKind::ExactMultiplyI64Immediate { .. }
                    | SelectedInstructionKind::ExactDivideU64 { .. }
                    | SelectedInstructionKind::ExactDivideI64 { .. }
                    | SelectedInstructionKind::ExactRemainderU64 { .. }
                    | SelectedInstructionKind::ExactRemainderI64 { .. }
                    | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                    | SelectedInstructionKind::ExactShiftRightI64 { .. }
                    | SelectedInstructionKind::ExactShiftRightU64 { .. }
            );
            let inst_may_clobber = is_call_like_inst(&inst.kind)
                || !inst.clobbers.is_empty()
                || !inst.implicit_defs.is_empty()
                || inst.operands.iter().any(|o| o.early_clobber);
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def) {
                    record_block_use(use_scope, op.virtual_register, b_idx);
                    let idx = op.virtual_register.0 as usize;
                    if (op.fixed_view.is_some() || op.tied_to.is_some() || op.early_clobber)
                        && idx < has_constrained_use.len()
                    {
                        has_constrained_use[idx] = true;
                        if inst_may_clobber {
                            has_clobbered_constrained_use[idx] = true;
                        }
                    }
                    if is_exact_arithmetic && idx < used_by_exact_arithmetic.len() {
                        used_by_exact_arithmetic[idx] = true;
                    }
                }
                // Two-address instructions place `tied_to` on the Def operand pointing
                // back to the Use operand whose physical register is overwritten.
                if let Some(tied_idx) = op.tied_to
                    && let Some(tied_op) = inst.operands.get(tied_idx as usize)
                {
                    let idx = tied_op.virtual_register.0 as usize;
                    if idx < has_constrained_use.len() {
                        has_constrained_use[idx] = true;
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) || inst_may_clobber
                        {
                            has_clobbered_constrained_use[idx] = true;
                        }
                    }
                }
            }
        }
        let term_operands = &terminator_instruction(&block.terminator).operands;
        for op in term_operands {
            if !matches!(op.access, RegisterOperandAccess::Def) {
                record_block_use(use_scope, op.virtual_register, b_idx);
                let idx = op.virtual_register.0 as usize;
                if (op.fixed_view.is_some() || op.tied_to.is_some() || op.early_clobber)
                    && idx < has_constrained_use.len()
                {
                    has_constrained_use[idx] = true;
                }
            }
            if let Some(tied_idx) = op.tied_to
                && let Some(tied_op) = term_operands.get(tied_idx as usize)
            {
                let idx = tied_op.virtual_register.0 as usize;
                if idx < has_constrained_use.len() {
                    has_constrained_use[idx] = true;
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(
                    role,
                    EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                ) {
                    mark_nonlocal(use_scope, reg);
                }
            });
        }
    }

    let other_origin_depends =
        |inst_id: SelectedInstructionId, allowed: VirtualRegisterId| -> bool {
            let start = origin_pairs.partition_point(|&(id, _)| id < inst_id);
            for &(id, reg) in &origin_pairs[start..] {
                if id != inst_id {
                    break;
                }
                if reg != allowed
                    && use_scope
                        .get(reg.0 as usize)
                        .copied()
                        .unwrap_or(USE_SCOPE_NONLOCAL)
                        != USE_SCOPE_UNUSED
                {
                    return true;
                }
            }
            false
        };

    let mut any_changed = false;
    let mut literal_interner = super::cleanup::LiteralContentInterner::default();
    let machine_id = function.machine;
    // Reusable per-block scratch buffers and O(1) stamp-cleared replacement table.
    let seen = &mut scratch.seen;
    let repl_map = &mut scratch.repl_map;
    let delete = &mut scratch.delete;

    for (b_idx, block) in function.blocks.iter_mut().enumerate() {
        let len = block.instructions.len();
        if len < 2 || (has_settlements && settled_blocks.contains(block.id.0)) {
            continue;
        }

        seen.clear();
        repl_map.clear();
        let mut block_replaced = false;
        delete.clear();
        delete.resize(len, false);

        for i in 0..len {
            if is_call_like_inst(&block.instructions[i].kind) {
                seen.clear();
                continue;
            }

            if (!has_mem_accesses || !mem_access_insts.contains(block.instructions[i].id.0))
                && is_inst_unprotected(&block.instructions[i], protected)
            {
                let inst = &block.instructions[i];
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted address/constant CSE key extraction; other instructions are skipped.
                let (key, dst, max_dist) = match inst.kind {
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        let raw_base = inst.operands[0].virtual_register;
                        let base = repl_map.get(raw_base.0).copied().unwrap_or(raw_base);
                        let dst = inst.operands[1].virtual_register;
                        if base != dst
                            && !protected.is_multi_def(base)
                            && !protected.is_multi_def(dst)
                            && let Some((class, scalar_type)) =
                                vreg_meta.get(dst.0 as usize).copied().flatten()
                        {
                            (
                                Some(PureKey::AddressOffset {
                                    base,
                                    byte_offset,
                                    class,
                                    scalar_type,
                                }),
                                Some(dst),
                                MAX_ADDR_CSE_DISTANCE,
                            )
                        } else {
                            (None, None, 0)
                        }
                    }
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def =>
                    {
                        let dst = inst.operands[0].virtual_register;
                        if !protected.is_multi_def(dst)
                            && let Some((class, scalar_type)) =
                                vreg_meta.get(dst.0 as usize).copied().flatten()
                        {
                            (
                                Some(PureKey::MaterializeI64 {
                                    value,
                                    class,
                                    scalar_type,
                                }),
                                Some(dst),
                                MAX_MAT_CSE_DISTANCE,
                            )
                        } else {
                            (None, None, 0)
                        }
                    }
                    SelectedInstructionKind::ImageAddress { reference }
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def =>
                    {
                        let dst = inst.operands[0].virtual_register;
                        let key_opt = if !protected.is_multi_def(dst)
                            && let Some((class, scalar_type)) =
                                vreg_meta.get(dst.0 as usize).copied().flatten()
                        {
                            match reference {
                                SelectedImageAddressReference::ByteLiteral { operation, place } => {
                                    if let Some(facts) = publication
                                        && let Some(published_literal) =
                                            super::cleanup::published_byte_literal(
                                                facts, machine_id, reference,
                                            )
                                    {
                                        let content_id = literal_interner
                                            .intern(published_literal.bytes.as_ref());
                                        Some(PureKey::ImageAddressContent {
                                            content_id,
                                            alignment: published_literal.alignment,
                                            class,
                                            scalar_type,
                                        })
                                    } else {
                                        Some(PureKey::ImageAddress {
                                            owner: None,
                                            operation,
                                            place,
                                            class,
                                            scalar_type,
                                        })
                                    }
                                }
                                SelectedImageAddressReference::InlinedByteLiteral {
                                    owner,
                                    operation,
                                    place,
                                } => {
                                    if let Some(facts) = publication
                                        && let Some(published_literal) =
                                            super::cleanup::published_byte_literal(
                                                facts, machine_id, reference,
                                            )
                                    {
                                        let content_id = literal_interner
                                            .intern(published_literal.bytes.as_ref());
                                        Some(PureKey::ImageAddressContent {
                                            content_id,
                                            alignment: published_literal.alignment,
                                            class,
                                            scalar_type,
                                        })
                                    } else {
                                        Some(PureKey::ImageAddress {
                                            owner: Some(owner),
                                            operation,
                                            place,
                                            class,
                                            scalar_type,
                                        })
                                    }
                                }
                                SelectedImageAddressReference::PrivateFunction { .. }
                                | SelectedImageAddressReference::NativeCodeLayout { .. }
                                | SelectedImageAddressReference::RetainedEntryStorageStart
                                | SelectedImageAddressReference::MachineDescriptor { .. } => None,
                            }
                        } else {
                            None
                        };
                        if let Some(pure_key) = key_opt {
                            (Some(pure_key), Some(dst), MAX_ADDR_CSE_DISTANCE)
                        } else {
                            (None, None, 0)
                        }
                    }
                    _ => (None, None, 0),
                };

                if let (Some(k), Some(dst)) = (key, dst) {
                    let dst_constrained = has_constrained_use
                        .get(dst.0 as usize)
                        .copied()
                        .unwrap_or(false);
                    let dst_clobbered_constrained = has_clobbered_constrained_use
                        .get(dst.0 as usize)
                        .copied()
                        .unwrap_or(false);
                    let inst_id = inst.id;
                    if let Some(&(prev_vreg, prev_idx)) = seen.get(&k) {
                        let local_only = !dst_constrained
                            && b_idx < USE_SCOPE_NONLOCAL as usize
                            && use_scope.get(dst.0 as usize).copied() == Some(b_idx as u32);
                        let exact_provenance_compatible = !used_by_exact_arithmetic
                            .get(dst.0 as usize)
                            .copied()
                            .unwrap_or(false)
                            || source_value_of(dst).is_none()
                            || source_value_of(dst) == source_value_of(prev_vreg);
                        let prov_ok = block.instructions[i].provenance.edges.is_empty()
                            && (block.instructions[i].provenance.work.is_empty()
                                || !(prev_idx + 1..i).any(|mid_idx| {
                                    !delete[mid_idx]
                                        && (block.instructions[mid_idx]
                                            .provenance
                                            .has_any_obligations()
                                            || block.instructions[mid_idx]
                                                .kind
                                                .is_call_or_barrier()
                                            || block.instructions[mid_idx].kind.effect().may_trap)
                                }))
                            && (block.instructions[i].provenance.work.is_empty()
                                && block.instructions[prev_idx].provenance.work.is_empty()
                                || {
                                    let mut trial = block.instructions[prev_idx].provenance.clone();
                                    merge_provenance_into(
                                        &mut trial,
                                        block.instructions[i].provenance.clone(),
                                    );
                                    trial.work_settles_only_claimed_sites()
                                });
                        if local_only
                            && (dst.0 as usize) <= max_vreg
                            && i - prev_idx <= max_dist
                            && !other_origin_depends(inst_id, dst)
                            && exact_provenance_compatible
                            && prov_ok
                        {
                            let preserved_image_owner = matches!(
                                block.instructions[prev_idx].kind,
                                SelectedInstructionKind::ImageAddress { .. }
                            )
                            .then(|| {
                                block.instructions[prev_idx]
                                    .provenance
                                    .operations
                                    .last()
                                    .copied()
                            })
                            .flatten();
                            let dead_prov = std::mem::take(&mut block.instructions[i].provenance);
                            merge_provenance_into(
                                &mut block.instructions[prev_idx].provenance,
                                dead_prov,
                            );
                            if let Some(owner_operation) = preserved_image_owner
                                && block.instructions[prev_idx].provenance.operations.last()
                                    != Some(&owner_operation)
                            {
                                block.instructions[prev_idx]
                                    .provenance
                                    .operations
                                    .push(owner_operation);
                            }
                            repl_map.insert(dst.0, prev_vreg);
                            block_replaced = true;
                            delete[i] = true;
                            continue;
                        }
                        if !dst_clobbered_constrained && let Some(entry) = seen.get_mut(&k) {
                            *entry = (dst, i);
                        }
                    } else if !dst_clobbered_constrained {
                        seen.insert(k, (dst, i));
                    }
                }
            }
        }

        if !block_replaced {
            continue;
        }
        any_changed = true;

        for (i, inst) in block.instructions.iter_mut().enumerate() {
            if delete[i] {
                continue;
            }
            for op in &mut inst.operands {
                if matches!(op.access, RegisterOperandAccess::Use)
                    && let Some(&mapped) = repl_map.get(op.virtual_register.0)
                {
                    op.virtual_register = mapped;
                }
            }
        }
        for op in
            &mut selected_instructions::terminator_instruction_mut(&mut block.terminator).operands
        {
            if matches!(op.access, RegisterOperandAccess::Use)
                && let Some(&mapped) = repl_map.get(op.virtual_register.0)
            {
                op.virtual_register = mapped;
            }
        }

        let mut idx = 0usize;
        block.instructions.retain(|_| {
            let keep = !delete[idx];
            idx += 1;
            keep
        });
    }

    any_changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use register_model::RegisterConstraintKey;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBoundarySettlement,
        SelectedFunctionContracts, SelectedInstructionProvenance, SelectedLocalStorageSlot,
        SelectedOperand, SelectedTerminator, VirtualRegister,
    };
    use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ValueId};
    use target::NativeTarget;

    #[test]
    fn cse_respects_spill_references_and_boundary_settlements() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let make_func = |spill_vreg1: bool, with_settlement: bool| SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: if spill_vreg1 {
                    vec![SelectedLocalStorageSlot {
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
                    }]
                } else {
                    vec![]
                },
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: if with_settlement {
                    vec![SelectedBoundarySettlement {
                        block: SelectedBlockId(0),
                        instruction_index: 2,
                        settlement:
                            selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                                edge: EdgeId::new(1).unwrap(),
                                execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                                    target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                                ),
                                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                                source: ValueId::new(1).unwrap(),
                            },
                    }]
                } else {
                    vec![]
                },
                structural_block_parameters: vec![],
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(42),
                        },
                        constraint: keys.materialize_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Def,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(42),
                        },
                        constraint: keys.materialize_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Def,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::CompareI64,
                        constraint: RegisterConstraintKey::instruction(1),
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(0),
                                access: RegisterOperandAccess::Use,
                                class: gpr,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(1),
                                access: RegisterOperandAccess::Use,
                                class: gpr,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };

        let mut func_spill = make_func(true, false);
        assert!(
            !cse_same_block_address_offsets_and_immediates(&mut func_spill),
            "must not eliminate duplicate MaterializeI64 when its register has a spill slot"
        );
        let mut func_settled = make_func(false, true);
        assert!(
            !cse_same_block_address_offsets_and_immediates(&mut func_settled),
            "must not delete instructions in a block with boundary_settlements"
        );
        let mut func_plain = make_func(false, false);
        assert!(
            cse_same_block_address_offsets_and_immediates(&mut func_plain),
            "should deduplicate MaterializeI64 when neither spill nor settlement blocks it"
        );
        assert_eq!(func_plain.blocks[0].instructions.len(), 2);

        // Negative twin: duplicate MaterializeI64 with inlined_obligations must not be deleted.
        let mut func_inlined_obl = make_func(false, false);
        func_inlined_obl.blocks[0].instructions[1]
            .provenance
            .push_inlined_obligation(
                MachineId::new(2).unwrap(),
                semantic_vocabulary::ObligationId::new(1).unwrap(),
            );
        assert!(
            !cse_same_block_address_offsets_and_immediates(&mut func_inlined_obl),
            "must not eliminate duplicate MaterializeI64 carrying inlined_obligations"
        );

        // Negative twin: duplicate MaterializeI64 carrying work must not hoist across an obligation barrier.
        let mut func_work_barrier = make_func(false, false);
        let op_id = semantic_vocabulary::OperationId::new(1).unwrap();
        func_work_barrier.blocks[0].instructions[1]
            .provenance
            .operations
            .push(op_id);
        func_work_barrier.blocks[0].instructions[1]
            .provenance
            .work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                units: 1,
            });
        let mut barrier_prov = SelectedInstructionProvenance::default();
        barrier_prov.push_inlined_obligation(
            MachineId::new(2).unwrap(),
            semantic_vocabulary::ObligationId::new(1).unwrap(),
        );
        func_work_barrier.blocks[0].instructions.insert(
            1,
            SelectedInstruction {
                id: SelectedInstructionId(99),
                kind: SelectedInstructionKind::CopyI64,
                constraint: keys.copy_i64,
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: barrier_prov,
            },
        );
        assert!(
            !cse_same_block_address_offsets_and_immediates(&mut func_work_barrier),
            "must not hoist provenance.work backward across an inlined_obligations barrier"
        );

        // Negative twin: duplicate MaterializeI64 with unclaimed work site must not be merged.
        let mut func_unclaimed_work = make_func(false, false);
        func_unclaimed_work.blocks[0].instructions[1]
            .provenance
            .work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                units: 1,
            });
        assert!(
            !cse_same_block_address_offsets_and_immediates(&mut func_unclaimed_work),
            "must not merge duplicate MaterializeI64 with unclaimed provenance.work site"
        );

        // Negative twin: duplicate MaterializeI64 with early_clobber operand must not be deleted.
        let mut func_early_clobber = make_func(false, false);
        func_early_clobber.blocks[0].instructions[1].operands[0].early_clobber = true;
        assert!(
            !cse_same_block_address_offsets_and_immediates(&mut func_early_clobber),
            "must not eliminate duplicate MaterializeI64 carrying an early_clobber operand"
        );

        // Negative twin: duplicate MaterializeI64 registers used with fixed_view constraints
        // (e.g. distinct ABI argument registers at a call site) must not be merged into one vreg.
        let mut func_fixed_use = make_func(false, false);
        func_fixed_use.blocks[0].instructions[2].operands[0].fixed_view =
            Some(register_model::RegisterViewId(0));
        func_fixed_use.blocks[0].instructions[2].operands[1].fixed_view =
            Some(register_model::RegisterViewId(1));
        assert!(
            !cse_same_block_address_offsets_and_immediates(&mut func_fixed_use),
            "must not merge duplicate MaterializeI64 whose uses carry fixed_view constraints"
        );

        // Negative twin: a MaterializeI64 used with a fixed_view at a clobbering instruction
        // must not be reused to replace a later unconstrained MaterializeI64.
        let mut func_fixed_prev = make_func(false, false);
        func_fixed_prev.blocks[0].instructions[2].operands[0].fixed_view =
            Some(register_model::RegisterViewId(0));
        func_fixed_prev.blocks[0].instructions[2].clobbers =
            register_model::RegisterUnitList::from(&[register_model::RegisterUnitId(0)][..]);
        assert!(
            !cse_same_block_address_offsets_and_immediates(&mut func_fixed_prev),
            "must not reuse a clobbered fixed_view-constrained MaterializeI64 as CSE replacement"
        );

        // Negative twin: a two-address Def operand with `tied_to: Some(0)` overwrites the
        // earlier MaterializeI64's physical register, so CSE must not reuse it for a later def.
        let attach_tied_def = |func: &mut SelectedFunction, tied_idx: u16| {
            std::sync::Arc::make_mut(&mut func.contracts)
                .virtual_registers
                .push(VirtualRegister {
                    id: VirtualRegisterId(2),
                    class: gpr,
                    scalar_type: ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(3),
                        operand: 2,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
            let mut ops: Vec<SelectedOperand> = func.blocks[0].instructions[2]
                .operands
                .iter()
                .copied()
                .collect();
            ops.push(SelectedOperand {
                operand: 2,
                virtual_register: VirtualRegisterId(2),
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: Some(tied_idx),
                early_clobber: false,
            });
            func.blocks[0].instructions[2].operands = ops.into();
        };
        let mut func_tied_prev = make_func(false, false);
        attach_tied_def(&mut func_tied_prev, 0);
        assert!(
            !cse_same_block_address_offsets_and_immediates(&mut func_tied_prev),
            "must not reuse a MaterializeI64 whose register is overwritten by a tied Def"
        );

        // Negative twin: a two-address Def operand with `tied_to: Some(1)` ties the later
        // MaterializeI64's physical register to the Def, so CSE must not replace it.
        let mut func_tied_dst = make_func(false, false);
        attach_tied_def(&mut func_tied_dst, 1);
        assert!(
            !cse_same_block_address_offsets_and_immediates(&mut func_tied_dst),
            "must not replace a MaterializeI64 targeted by a Def operand's tied_to constraint"
        );

        // Positive/negative twin for split_aarch64_large_address_offsets with SpillAddress.
        let make_split_func = |with_spill: bool| SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                structural_block_parameters: vec![],
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        class: gpr,
                        scalar_type: ty,
                        origin: if with_spill {
                            VirtualRegisterOrigin::SpillAddress {
                                instruction: SelectedInstructionId(3),
                                register: VirtualRegisterId(1),
                            }
                        } else {
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 1,
                            }
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::AddressOffset {
                            byte_offset: 0x1008,
                        },
                        constraint: keys.address_offset.unwrap(),
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(0),
                                access: RegisterOperandAccess::Use,
                                class: gpr,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(1),
                                access: RegisterOperandAccess::Def,
                                class: gpr,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                        constraint: keys.load64.unwrap(),
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(1),
                                access: RegisterOperandAccess::Use,
                                class: gpr,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(2),
                                access: RegisterOperandAccess::Def,
                                class: gpr,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };

        let mut split_spilled = make_split_func(true);
        assert!(
            !split_aarch64_large_address_offsets(&mut split_spilled, &env),
            "must not split AddressOffset whose result is referenced by SpillAddress"
        );
        let mut split_plain = make_split_func(false);
        assert!(
            split_aarch64_large_address_offsets(&mut split_plain, &env),
            "should split large AddressOffset when not spill-referenced"
        );
    }
}
