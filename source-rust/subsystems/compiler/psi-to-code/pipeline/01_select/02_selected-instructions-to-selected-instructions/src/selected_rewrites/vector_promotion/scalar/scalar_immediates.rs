// Intra-block scalar constant folding, target-immediate folding, redundant
// zero-extension/mask elision, and `ByteViewAddress` reassociation for
// `vector_promotion`.

use super::cleanup::{collect_used_vregs, is_pure_scalar_provenance, merge_provenance_into};
use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

struct MultiDefLookup<F>(F);

impl<F: Fn(VirtualRegisterId) -> bool> MultiDefLookup<F> {
    #[inline]
    fn contains(&self, v: &VirtualRegisterId) -> bool {
        (self.0)(*v)
    }
}

/// Generation-stamped O(1) map keyed by dense `VirtualRegisterId`.
struct VregStampMap<V>(StampMap<V>);

impl<V> VregStampMap<V> {
    #[inline]
    fn new() -> Self {
        Self(StampMap::new())
    }

    #[inline]
    fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    fn insert(&mut self, key: VirtualRegisterId, value: V) -> Option<V> {
        self.0.insert(key.0, value)
    }

    #[inline]
    fn get(&self, key: &VirtualRegisterId) -> Option<&V> {
        self.0.get(key.0)
    }

    #[inline]
    fn contains_key(&self, key: &VirtualRegisterId) -> bool {
        self.0.contains_key(key.0)
    }

    #[inline]
    fn remove(&mut self, key: &VirtualRegisterId) -> Option<V> {
        self.0.remove(key.0)
    }

    #[inline]
    fn get_or_insert_with(
        &mut self,
        key: VirtualRegisterId,
        default: impl FnOnce() -> V,
    ) -> &mut V {
        self.0.get_or_insert_with(key.0, default)
    }
}

#[inline]
fn is_clean_within(clean_bits: &VregStampMap<u8>, key: VirtualRegisterId, max_width: u8) -> bool {
    clean_bits.get(&key).is_some_and(|&bits| bits <= max_width)
}

#[inline]
fn clear_dst_facts(
    dst: VirtualRegisterId,
    consts: &mut VregStampMap<u64>,
    clean_bits: &mut VregStampMap<u8>,
    masked_mod64: &mut VregStampMap<VirtualRegisterId>,
    linear_offset: &mut VregStampMap<(VirtualRegisterId, u64)>,
) {
    consts.remove(&dst);
    clean_bits.remove(&dst);
    masked_mod64.remove(&dst);
    linear_offset.remove(&dst);
}

#[inline]
fn is_work_motion_barrier(inst: &SelectedInstruction) -> bool {
    inst.kind.is_call_or_barrier()
        || inst.kind.effect().may_trap
        || inst.provenance.has_any_obligations()
}

#[inline]
fn row_effects_fit(row: &RegisterInstructionConstraint, existing: &SelectedInstruction) -> bool {
    row.implicit_uses == existing.implicit_uses
        && existing
            .implicit_defs
            .iter()
            .all(|u| row.implicit_defs.contains(u))
        && row
            .implicit_defs
            .iter()
            .all(|u| existing.implicit_defs.contains(u) || existing.clobbers.contains(u))
        && row
            .clobbers
            .iter()
            .all(|u| existing.clobbers.contains(u) || existing.implicit_defs.contains(u))
}

#[inline]
fn record_const_and_bits(
    consts: &mut VregStampMap<u64>,
    clean_bits: &mut VregStampMap<u8>,
    dst: VirtualRegisterId,
    value: u64,
) {
    consts.insert(dst, value);
    clean_bits.insert(dst, (64 - value.leading_zeros()) as u8);
}

/// Records the first `(block, inst)` site folding a virtual register, with O(1)
/// deduplication via `StampMap` and deterministic sorted iteration.
struct FirstFoldMap {
    seen: StampMap<()>,
    entries: Vec<(VirtualRegisterId, (usize, usize))>,
}

impl FirstFoldMap {
    fn new() -> Self {
        Self {
            seen: StampMap::new(),
            entries: Vec::new(),
        }
    }

    #[inline]
    fn insert_first(&mut self, key: VirtualRegisterId, site: (usize, usize)) {
        if self.seen.insert(key.0, ()).is_none() {
            self.entries.push((key, site));
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    fn clear(&mut self) {
        self.seen.clear();
        self.entries.clear();
    }

    fn sorted_entries(&mut self) -> &[(VirtualRegisterId, (usize, usize))] {
        if !self.entries.is_sorted_by_key(|&(vreg, _)| vreg) {
            self.entries.sort_unstable_by_key(|&(vreg, _)| vreg);
        }
        &self.entries
    }
}

/// Reusable per-block `(lhs, rhs) -> dst` table for `ByteViewAddress` reassociation.
struct BvaTable {
    entries: Vec<((VirtualRegisterId, VirtualRegisterId), VirtualRegisterId)>,
}

impl BvaTable {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.entries.clear();
    }

    #[inline]
    fn get(&self, key: &(VirtualRegisterId, VirtualRegisterId)) -> Option<&VirtualRegisterId> {
        self.entries
            .iter()
            .find_map(|(k, v)| (k == key).then_some(v))
    }

    #[inline]
    fn insert_first(
        &mut self,
        key: (VirtualRegisterId, VirtualRegisterId),
        dst: VirtualRegisterId,
    ) {
        if !self.entries.iter().any(|(k, _)| *k == key) {
            self.entries.push((key, dst));
        }
    }
}

/// Commute a conditional branch terminator after swapping `CompareI64(const_lhs, rhs)`
/// into `CompareI64Zero(rhs)` / `CompareI64Immediate(rhs, const_lhs)`.
/// Only symmetric equality branches and unsigned ordering branches (which have exact
/// mirror variants in `SelectedTerminator`) are commuted; signed ordering branches and
/// case-dispatch continuations fail closed.
fn commute_branch_for_swapped_compare(
    terminator: &mut selected_instructions::SelectedTerminator,
    compare_flag_defs: &[register_model::RegisterUnitId],
) -> bool {
    use selected_instructions::{
        SelectedInstructionKind as Op, SelectedSuccessorRole, SelectedTerminator as Term,
    };
    let check_branch = |inst: &SelectedInstruction,
                        expected_kind: Op,
                        first: &selected_instructions::SelectedSuccessor,
                        second: &selected_instructions::SelectedSuccessor|
     -> bool {
        inst.kind == expected_kind
            && inst.operands.is_empty()
            && inst
                .implicit_uses
                .iter()
                .any(|unit| compare_flag_defs.contains(unit))
            && first.role != SelectedSuccessorRole::CaseDispatchContinuation
            && second.role != SelectedSuccessorRole::CaseDispatchContinuation
    };
    match terminator {
        Term::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } => check_branch(
            instruction,
            Op::ConditionalBranchNonZero,
            when_nonzero,
            when_zero,
        ),
        Term::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } => check_branch(
            instruction,
            Op::ConditionalBranchZero,
            when_zero,
            when_nonzero,
        ),
        Term::ConditionalBranchU64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => {
            if !check_branch(
                instruction,
                Op::ConditionalBranchU64LessThan,
                when_less,
                when_not_less,
            ) {
                return false;
            }
            let mut branch = instruction.clone();
            branch.kind = Op::ConditionalBranchU64GreaterThan;
            let when_greater = when_less.clone();
            let when_less_or_equal = when_not_less.clone();
            *terminator = Term::ConditionalBranchU64GreaterThan {
                instruction: branch,
                when_greater,
                when_less_or_equal,
            };
            true
        }
        Term::ConditionalBranchU64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => {
            if !check_branch(
                instruction,
                Op::ConditionalBranchU64GreaterOrEqual,
                when_not_less,
                when_less,
            ) {
                return false;
            }
            let mut branch = instruction.clone();
            branch.kind = Op::ConditionalBranchU64LessOrEqual;
            let when_less_or_equal = when_not_less.clone();
            let when_greater = when_less.clone();
            *terminator = Term::ConditionalBranchU64LessOrEqual {
                instruction: branch,
                when_less_or_equal,
                when_greater,
            };
            true
        }
        Term::ConditionalBranchU64LessOrEqual {
            instruction,
            when_less_or_equal,
            when_greater,
        } => {
            if !check_branch(
                instruction,
                Op::ConditionalBranchU64LessOrEqual,
                when_less_or_equal,
                when_greater,
            ) {
                return false;
            }
            let mut branch = instruction.clone();
            branch.kind = Op::ConditionalBranchU64GreaterOrEqual;
            let when_not_less = when_less_or_equal.clone();
            let when_less = when_greater.clone();
            *terminator = Term::ConditionalBranchU64GreaterOrEqual {
                instruction: branch,
                when_not_less,
                when_less,
            };
            true
        }
        Term::ConditionalBranchU64GreaterThan {
            instruction,
            when_greater,
            when_less_or_equal,
        } => {
            if !check_branch(
                instruction,
                Op::ConditionalBranchU64GreaterThan,
                when_greater,
                when_less_or_equal,
            ) {
                return false;
            }
            let mut branch = instruction.clone();
            branch.kind = Op::ConditionalBranchU64LessThan;
            let when_less = when_greater.clone();
            let when_not_less = when_less_or_equal.clone();
            *terminator = Term::ConditionalBranchU64LessThan {
                instruction: branch,
                when_less,
                when_not_less,
            };
            true
        }
        Term::ConditionalBranchI64LessThan { .. }
        | Term::ConditionalBranchI64GreaterOrEqual { .. }
        | Term::Jump { .. }
        | Term::TailCall { .. }
        | Term::Return { .. }
        | Term::Crash { .. }
        | Term::PrivilegeExit { .. }
        | Term::HostedExitProcess { .. }
        | Term::InvokeNoNormal { .. }
        | Term::EliminateEmpty { .. }
        | Term::OperationInvokeNoNormal { .. }
        | Term::OperationTrap { .. } => false,
    }
}

/// Grow-only per-worker scratch recycled across every `fold_scalar_immediates` call.
pub(crate) struct ScalarImmScratch {
    mem_access_insts: StampSet,
    def_counts: VregStampMap<u8>,
    block_entry_param_seen: StampSet,
    global_consts: VregStampMap<u64>,
    global_masked_mod64: VregStampMap<VirtualRegisterId>,
    mask6_defs: VregStampMap<(usize, usize)>,
    const_defs: VregStampMap<(usize, usize)>,
    folded_into: FirstFoldMap,
    folded_mask6_into: FirstFoldMap,
    consts: VregStampMap<u64>,
    clean_bits: VregStampMap<u8>,
    masked_mod64: VregStampMap<VirtualRegisterId>,
    linear_offset: VregStampMap<(VirtualRegisterId, u64)>,
    indexed_bva: BvaTable,
}

impl Default for ScalarImmScratch {
    fn default() -> Self {
        Self {
            mem_access_insts: StampSet::new(),
            def_counts: VregStampMap::new(),
            block_entry_param_seen: StampSet::new(),
            global_consts: VregStampMap::new(),
            global_masked_mod64: VregStampMap::new(),
            mask6_defs: VregStampMap::new(),
            const_defs: VregStampMap::new(),
            folded_into: FirstFoldMap::new(),
            folded_mask6_into: FirstFoldMap::new(),
            consts: VregStampMap::new(),
            clean_bits: VregStampMap::new(),
            masked_mod64: VregStampMap::new(),
            linear_offset: VregStampMap::new(),
            indexed_bva: BvaTable::new(),
        }
    }
}

/// Intra-block scalar constant and u12 immediate folding for three-address targets (AArch64):
/// - `MultiplyI64` / `WrappingAddI64` / `WrappingSubtractI64` / `ByteViewAddress` on two constants -> `MaterializeI64`
/// - Fold arithmetic and comparisons when the target admits the immediate.
///   This includes Arm64's 12-bit field shifted left by 12. Zero can use
///   a copy or zero comparison. Wrapping adds can use an address offset.
/// - 64-bit register shifts whose count is `BitwiseAndI64Mask { width: 6 }` (`& 63`) -> elide redundant mask
#[cfg(test)]
pub(super) fn fold_scalar_immediates(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    let mut scratch = ScalarImmScratch::default();
    fold_scalar_immediates_with_scratch(function, environment, keys, is_multi_def, &mut scratch)
}

pub(super) fn fold_scalar_immediates_with_scratch(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    scratch: &mut ScalarImmScratch,
) -> bool {
    let multi_def_vregs = MultiDefLookup(is_multi_def);
    let mat_row = environment.constraint(keys.materialize_i64);
    let copy_row = environment.constraint(keys.copy_i64);
    let ext_row = environment.constraint(keys.extend_integer_word);
    let ao_key = keys.address_offset;
    let ao_row = ao_key.and_then(|k| environment.constraint(k));
    let add_imm_row = environment.constraint(keys.add_i64_immediate);
    let sub_imm_row = environment.constraint(keys.subtract_i64_immediate);
    let cmp0_row = environment.constraint(keys.compare_i64_zero);
    let cmp_imm_row = environment.constraint(keys.compare_i64_immediate);
    let arch = environment.physical().model().architecture;
    let is_x86_64 = arch == target::Architecture::X86_64;
    let is_aarch64 = arch == target::Architecture::Aarch64;
    let can_encode_logical_imm = |mask: u64| -> bool {
        (is_x86_64 && i32::try_from(mask as i64).is_ok())
            || (is_aarch64
                && selected_instructions::instructions::aarch64_logical_immediate_encoding(mask)
                    .is_some())
    };

    let has_mem_accesses = !function.memory_accesses.is_empty();
    let mem_access_insts = &mut scratch.mem_access_insts;
    mem_access_insts.clear();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let can_rewrite = |row: &RegisterInstructionConstraint,
                       expected_len: usize,
                       existing: &SelectedInstruction|
     -> bool {
        (!has_mem_accesses || !mem_access_insts.contains(existing.id.0))
            && row.operands.len() == expected_len
            && row
                .operands
                .iter()
                .all(|o| o.tied_to.is_none() && o.fixed_view.is_none())
            && row_effects_fit(row, existing)
    };
    let def_counts = &mut scratch.def_counts;
    def_counts.clear();
    let block_entry_param_seen = &mut scratch.block_entry_param_seen;
    block_entry_param_seen.clear();
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || (matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
                && block_entry_param_seen.insert(reg.id.0))
        {
            let count = def_counts.get_or_insert_with(reg.id, || 0);
            *count = count.saturating_add(1);
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let count = def_counts.get_or_insert_with(op.virtual_register, || 0);
                    *count = count.saturating_add(1);
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            if matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                let count = def_counts.get_or_insert_with(op.virtual_register, || 0);
                *count = count.saturating_add(1);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                    && block_entry_param_seen.insert(reg.0)
                {
                    let count = def_counts.get_or_insert_with(reg, || 0);
                    *count = count.saturating_add(1);
                }
            });
        }
    }
    let global_consts = &mut scratch.global_consts;
    global_consts.clear();
    let global_masked_mod64 = &mut scratch.global_masked_mod64;
    global_masked_mod64.clear();
    let mask6_defs = &mut scratch.mask6_defs;
    mask6_defs.clear();
    for (b_idx, block) in function.blocks.iter().enumerate() {
        for (i_idx, inst) in block.instructions.iter().enumerate() {
            let has_fixed_or_tied = inst.operands.iter().any(|o| {
                o.fixed_view.is_some()
                    || o.tied_to.is_some()
                    || (o.access != RegisterOperandAccess::Def && o.early_clobber)
            });
            if has_fixed_or_tied {
                continue;
            }
            #[allow(clippy::wildcard_enum_match_arm)]
            // Constant and mod-64 mask pre-scan only collects MaterializeI64 and BitwiseAndI64Mask; other instructions are skipped.
            match inst.kind {
                SelectedInstructionKind::MaterializeI64 { value } if inst.operands.len() == 1 => {
                    let dst = inst.operands[0].virtual_register;
                    if !multi_def_vregs.contains(&dst)
                        && def_counts.get(&dst).copied() == Some(1)
                        && let Some(v) = integer_value_to_u64(value)
                    {
                        global_consts.insert(dst, v);
                    }
                }
                SelectedInstructionKind::BitwiseAndI64Mask { width: 6 }
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].class == inst.operands[1].class =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !multi_def_vregs.contains(&dst)
                        && !multi_def_vregs.contains(&src)
                        && def_counts.get(&dst).copied() == Some(1)
                        && def_counts.get(&src).copied().unwrap_or(0) <= 1
                    {
                        global_masked_mod64.insert(dst, src);
                        if inst.provenance.edges.is_empty()
                            && !inst.provenance.has_any_obligations()
                        {
                            mask6_defs.insert(dst, (b_idx, i_idx));
                        }
                    }
                }
                _ => {}
            }
        }
    }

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
    let mut indexed_bva = std::mem::replace(&mut scratch.indexed_bva, BvaTable::new());

    let mut changed = false;
    for (b_idx, block) in function.blocks.iter_mut().enumerate() {
        consts.clear();
        clean_bits.clear();
        masked_mod64.clear();
        linear_offset.clear();
        indexed_bva.clear();
        let mut pending_commuted_compare: Option<(
            usize,
            VirtualRegisterId,
            VirtualRegisterId,
            SelectedInstructionKind,
            RegisterConstraintKey,
            &RegisterInstructionConstraint,
        )> = None;
        for (i_idx, inst) in block.instructions.iter_mut().enumerate() {
            if pending_commuted_compare.is_some()
                && (inst.kind.effect().touches_flags
                    || !inst.implicit_uses.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.clobbers.is_empty())
            {
                pending_commuted_compare = None;
            }
            let get_const = |v: VirtualRegisterId, consts: &VregStampMap<u64>| {
                consts.get(&v).or_else(|| global_consts.get(&v)).copied()
            };
            let mut rewrite = |inst: &mut SelectedInstruction,
                               kind: SelectedInstructionKind,
                               key: RegisterConstraintKey,
                               row: &RegisterInstructionConstraint,
                               vregs: &[VirtualRegisterId]| {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) && const_defs.contains_key(&op.virtual_register)
                        && !vregs.contains(&op.virtual_register)
                    {
                        folded_into.insert_first(op.virtual_register, (b_idx, i_idx));
                    }
                }
                inst.kind = kind;
                inst.constraint = key;
                inst.operands = make_operands(row, vregs).into();
                inst.implicit_uses = (row.implicit_uses).as_slice().into();
                inst.implicit_defs = (row.implicit_defs).as_slice().into();
                inst.clobbers = (row.clobbers).as_slice().into();
                changed = true;
            };
            let has_fixed_or_tied = inst.operands.iter().any(|o| {
                o.fixed_view.is_some()
                    || o.tied_to.is_some()
                    || (o.access != RegisterOperandAccess::Def && o.early_clobber)
            });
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
                && inst.operands.iter().all(|o| o.tied_to.is_none())
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber;
            if !has_fixed_or_tied {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted immediate-folding peephole match; unmatched instructions are left unchanged.
                match inst.kind {
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1 =>
                    {
                        let dst = inst.operands[0].virtual_register;
                        if !multi_def_vregs.contains(&dst)
                            && inst.provenance.edges.is_empty()
                            && !inst.provenance.has_any_obligations()
                        {
                            const_defs.insert(dst, (b_idx, i_idx));
                        }
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&dst)
                            && let Some(v) = integer_value_to_u64(value)
                        {
                            record_const_and_bits(&mut consts, &mut clean_bits, dst, v);
                        }
                        continue;
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        let src_bits = clean_bits.get(&src).copied();
                        let src_lin = linear_offset.get(&src).copied();
                        let src_mod64 = masked_mod64.get(&src).copied();
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&dst) {
                            if let Some(v) = src_const {
                                consts.insert(dst, v);
                            }
                            if let Some(b) = src_bits {
                                clean_bits.insert(dst, b);
                            }
                            if let Some(lin) = src_lin {
                                linear_offset.insert(dst, lin);
                            }
                            if let Some(raw) = src_mod64 {
                                masked_mod64.insert(dst, raw);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        let src_lin = linear_offset.get(&src).copied();
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let Some(c) = src_const
                            && let Some(row) = mat_row
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c.wrapping_add(u64::from(byte_offset));
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                            continue;
                        }
                        if !multi_def_vregs.contains(&dst) && !multi_def_vregs.contains(&src) {
                            let (root, base_off) = src_lin.unwrap_or((src, 0));
                            if let Some(total) = base_off.checked_add(u64::from(byte_offset)) {
                                linear_offset.insert(dst, (root, total));
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        let src_lin = linear_offset.get(&src).copied();
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(c), Some(imm), Some(row)) =
                            (src_const, integer_value_to_u64(immediate), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c.wrapping_add(imm);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                            continue;
                        }
                        if !multi_def_vregs.contains(&dst)
                            && !multi_def_vregs.contains(&src)
                            && let Some(imm) = integer_value_to_u64(immediate)
                        {
                            let (root, base_off) = src_lin.unwrap_or((src, 0));
                            if let Some(total) = base_off.checked_add(imm) {
                                linear_offset.insert(dst, (root, total));
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(c), Some(imm), Some(row)) =
                            (src_const, integer_value_to_u64(immediate), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c.wrapping_sub(imm);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(c), Some(row)) = (src_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c.wrapping_shl(u32::from(shift));
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ShiftRightU64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        let src_bits = clean_bits.get(&src).copied();
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(c), Some(row)) = (src_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c.wrapping_shr(u32::from(shift));
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                        } else if !multi_def_vregs.contains(&dst) {
                            let rem = 64u8.saturating_sub(shift);
                            let out_bits = src_bits.unwrap_or(64).saturating_sub(shift).min(rem);
                            clean_bits.insert(dst, out_bits);
                        }
                        continue;
                    }
                    SelectedInstructionKind::ShiftRightI64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(c), Some(row)) = (src_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = ((c as i64).wrapping_shr(u32::from(shift))) as u64;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::RotateRightI64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(c), Some(row)) = (src_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c.rotate_right(u32::from(shift));
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::RotateRightI32Immediate { shift }
                        if inst.operands.len() == 2 && (1..=31).contains(&shift) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(c), Some(row)) = (src_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = u64::from((c as u32).rotate_right(u32::from(shift)));
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                        } else if !multi_def_vregs.contains(&dst) {
                            clean_bits.insert(dst, 32);
                        }
                        continue;
                    }
                    SelectedInstructionKind::WrappingAddI64Immediate { offset }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(c), Some(row)) = (src_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c.wrapping_add(i64::from(offset) as u64);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseAndI64Immediate { mask }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(c), Some(row)) = (src_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c & mask;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                        } else if !multi_def_vregs.contains(&dst) {
                            clean_bits.insert(dst, (64 - mask.leading_zeros()) as u8);
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseOrI64Immediate { mask }
                    | SelectedInstructionKind::BitwiseXorI64Immediate { mask }
                        if inst.operands.len() == 2 =>
                    {
                        let is_or = matches!(
                            inst.kind,
                            SelectedInstructionKind::BitwiseOrI64Immediate { .. }
                        );
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(c), Some(row)) = (src_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = if is_or { c | mask } else { c ^ mask };
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ExtractBitsU64 { shift, width }
                        if inst.operands.len() == 2
                            && shift >= 1
                            && width >= 1
                            && u16::from(shift) + u16::from(width) <= 64 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let src_const = get_const(src, &consts);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let (Some(c), Some(row)) = (src_const, mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let shifted = c >> shift;
                            let val = if width == 64 {
                                shifted
                            } else {
                                shifted & ((1u64 << width) - 1)
                            };
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                        } else if !multi_def_vregs.contains(&dst) {
                            clean_bits.insert(dst, width);
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width }
                        if inst.operands.len() == 2 && (1..=63).contains(&width) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let mask = (1u64 << width) - 1;
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c & mask;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                            continue;
                        }
                        let mut kept_mask6 = false;
                        if is_clean_within(&clean_bits, src, width)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[src, dst],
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
                            rewrite(inst, zext, keys.copy_i64, row, &[src, dst]);
                        } else if width == 6 {
                            kept_mask6 = true;
                        }
                        let out_bits = clean_bits.get(&src).copied().unwrap_or(64).min(width);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&dst) {
                            clean_bits.insert(dst, out_bits);
                            if kept_mask6 && !multi_def_vregs.contains(&src) {
                                masked_mod64.insert(dst, src);
                                if inst.provenance.edges.is_empty()
                                    && !inst.provenance.has_any_obligations()
                                {
                                    mask6_defs.insert(dst, (b_idx, i_idx));
                                }
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::Load8 { .. }
                    | SelectedInstructionKind::Load8Frame { .. }
                    | SelectedInstructionKind::Load8Indexed => {
                        if let Some(dst_op) = inst
                            .operands
                            .iter()
                            .find(|o| o.access == RegisterOperandAccess::Def)
                        {
                            let dst = dst_op.virtual_register;
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                clean_bits.insert(dst, 8);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::Load16 { .. }
                    | SelectedInstructionKind::Load16Frame { .. }
                    | SelectedInstructionKind::Load16Indexed => {
                        if let Some(dst_op) = inst
                            .operands
                            .iter()
                            .find(|o| o.access == RegisterOperandAccess::Def)
                        {
                            let dst = dst_op.virtual_register;
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                clean_bits.insert(dst, 16);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Load32Frame { .. }
                    | SelectedInstructionKind::Load32Indexed => {
                        if let Some(dst_op) = inst
                            .operands
                            .iter()
                            .find(|o| o.access == RegisterOperandAccess::Def)
                        {
                            let dst = dst_op.virtual_register;
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                clean_bits.insert(dst, 32);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU8 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c & 0xff;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                            continue;
                        }
                        if is_clean_within(&clean_bits, src, 8)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[src, dst],
                            );
                        }
                        let out_bits = clean_bits.get(&src).copied().unwrap_or(8).min(8);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&dst) {
                            clean_bits.insert(dst, out_bits);
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU16 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c & 0xffff;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                            continue;
                        }
                        if is_clean_within(&clean_bits, src, 16)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[src, dst],
                            );
                        }
                        let out_bits = clean_bits.get(&src).copied().unwrap_or(16).min(16);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&dst) {
                            clean_bits.insert(dst, out_bits);
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU32 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = c & 0xffff_ffff;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                            continue;
                        }
                        if is_clean_within(&clean_bits, src, 32)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[src, dst],
                            );
                        }
                        let out_bits = clean_bits.get(&src).copied().unwrap_or(32).min(32);
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&dst) {
                            clean_bits.insert(dst, out_bits);
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if !multi_def_vregs.contains(&dst) {
                            if width <= 32 {
                                clean_bits.insert(dst, width);
                            }
                            if width == 6 && !multi_def_vregs.contains(&src) {
                                masked_mod64.insert(dst, src);
                                if inst.provenance.edges.is_empty()
                                    && !inst.provenance.has_any_obligations()
                                {
                                    mask6_defs.insert(dst, (b_idx, i_idx));
                                }
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseAndI64 if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let (Some(a), Some(b), Some(row)) =
                            (get_const(lhs, &consts), get_const(rhs, &consts), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = a & b;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                            continue;
                        }
                        if lhs == rhs
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[lhs, dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            continue;
                        }
                        let pair = get_const(rhs, &consts)
                            .map(|c| (lhs, c))
                            .or_else(|| get_const(lhs, &consts).map(|c| (rhs, c)));
                        let mut new_mask6_base = None;
                        if let Some((base, c)) = pair
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            if c == 0
                                && let Some(mrow) = mat_row
                                && can_rewrite(mrow, 1, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::MaterializeI64 {
                                        value: IntegerValue::Unsigned(0),
                                    },
                                    keys.materialize_i64,
                                    mrow,
                                    &[dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                if !multi_def_vregs.contains(&dst) {
                                    consts.insert(dst, 0);
                                    clean_bits.insert(dst, 0);
                                }
                                continue;
                            } else if c == u64::MAX
                                || (c > 0
                                    && c < u64::MAX
                                    && (c & (c + 1)) == 0
                                    && is_clean_within(
                                        &clean_bits,
                                        base,
                                        (c + 1).trailing_zeros() as u8,
                                    ))
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                            } else if c == 0xff {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ZeroExtendU8,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                            } else if c == 0xffff {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ZeroExtendU16,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                            } else if c == 0xffff_ffff {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ZeroExtendU32,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                            } else if (1..=0x7fff_ffff).contains(&c)
                                && (c & (c + 1)) == 0
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                let width = (c + 1).trailing_zeros() as u8;
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::BitwiseAndI64Mask { width },
                                    keys.extend_integer_word,
                                    erow,
                                    &[base, dst],
                                );
                                if width == 6
                                    && !multi_def_vregs.contains(&dst)
                                    && !multi_def_vregs.contains(&base)
                                {
                                    new_mask6_base = Some(base);
                                }
                            } else if can_encode_logical_imm(c)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::BitwiseAndI64Immediate { mask: c },
                                    keys.extend_integer_word,
                                    erow,
                                    &[base, dst],
                                );
                            }
                        }
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        if let Some(base) = new_mask6_base {
                            masked_mod64.insert(dst, base);
                            if inst.provenance.edges.is_empty()
                                && !inst.provenance.has_any_obligations()
                            {
                                mask6_defs.insert(dst, (b_idx, i_idx));
                            }
                        }
                        if !multi_def_vregs.contains(&dst)
                            && let Some((_, c)) = pair
                        {
                            clean_bits.insert(dst, (64 - c.leading_zeros()) as u8);
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseXorI64 if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if lhs == rhs
                            && let Some(row) = mat_row
                            && can_rewrite(row, 1, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(0),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, 0);
                            }
                            continue;
                        }
                        if let (Some(a), Some(b), Some(row)) =
                            (get_const(lhs, &consts), get_const(rhs, &consts), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = a ^ b;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                            continue;
                        }
                        let pair = get_const(rhs, &consts)
                            .map(|c| (lhs, c))
                            .or_else(|| get_const(lhs, &consts).map(|c| (rhs, c)));
                        if let Some((base, c)) = pair {
                            if c == 0
                                && let Some(row) = copy_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                            } else if can_encode_logical_imm(c)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::BitwiseXorI64Immediate { mask: c },
                                    keys.extend_integer_word,
                                    erow,
                                    &[base, dst],
                                );
                            }
                        }
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        continue;
                    }
                    SelectedInstructionKind::BitwiseOrI64 if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if lhs == rhs
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[lhs, dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            continue;
                        }
                        if let (Some(a), Some(b), Some(row)) =
                            (get_const(lhs, &consts), get_const(rhs, &consts), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let val = a | b;
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(val)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, val);
                            }
                            continue;
                        }
                        let pair = get_const(rhs, &consts)
                            .map(|c| (lhs, c))
                            .or_else(|| get_const(lhs, &consts).map(|c| (rhs, c)));
                        if let Some((base, c)) = pair {
                            if c == 0
                                && let Some(row) = copy_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                            } else if c == u64::MAX
                                && let Some(mrow) = mat_row
                                && can_rewrite(mrow, 1, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::MaterializeI64 {
                                        value: IntegerValue::Unsigned(u128::from(u64::MAX)),
                                    },
                                    keys.materialize_i64,
                                    mrow,
                                    &[dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                if !multi_def_vregs.contains(&dst) {
                                    consts.insert(dst, u64::MAX);
                                    clean_bits.insert(dst, 64);
                                }
                                continue;
                            } else if can_encode_logical_imm(c)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::BitwiseOrI64Immediate { mask: c },
                                    keys.extend_integer_word,
                                    erow,
                                    &[base, dst],
                                );
                            }
                        }
                        clear_dst_facts(
                            dst,
                            &mut consts,
                            &mut clean_bits,
                            &mut masked_mod64,
                            &mut linear_offset,
                        );
                        continue;
                    }
                    SelectedInstructionKind::WrappingMultiplyI64
                    | SelectedInstructionKind::ExactMultiplyI64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let (Some(&a), Some(&b), Some(row)) =
                            (consts.get(&lhs), consts.get(&rhs), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let prod = a.wrapping_mul(b);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(prod)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, prod);
                            }
                            continue;
                        }
                        let pair = consts
                            .get(&rhs)
                            .copied()
                            .map(|c| (lhs, c))
                            .or_else(|| consts.get(&lhs).copied().map(|c| (rhs, c)));
                        if let Some((base, c)) = pair
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            if c == 1 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if c >= 2
                                && c.is_power_of_two()
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftLeftI64Immediate {
                                        shift: c.trailing_zeros() as u8,
                                    },
                                    keys.extend_integer_word,
                                    erow,
                                    &[base, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingShiftLeftI64
                    | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some(c) = get_const(rhs, &consts)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            if c == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if (1..=63).contains(&c)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftLeftI64Immediate {
                                        shift: c as u8,
                                    },
                                    keys.extend_integer_word,
                                    erow,
                                    &[lhs, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingShiftRightU64
                    | SelectedInstructionKind::ExactShiftRightU64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some(c) = get_const(rhs, &consts)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            if c == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if (1..=63).contains(&c)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftRightU64Immediate {
                                        shift: c as u8,
                                    },
                                    keys.extend_integer_word,
                                    erow,
                                    &[lhs, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                if !multi_def_vregs.contains(&dst) {
                                    let out_bits = 64u8.saturating_sub(c as u8);
                                    clean_bits.insert(dst, out_bits);
                                }
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingShiftRightI64
                    | SelectedInstructionKind::ExactShiftRightI64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some(c) = get_const(rhs, &consts)
                            && let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            if c == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if (1..=63).contains(&c)
                                && let Some(erow) = ext_row
                                && can_rewrite(erow, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::ShiftRightI64Immediate {
                                        shift: c as u8,
                                    },
                                    keys.extend_integer_word,
                                    erow,
                                    &[lhs, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingSubtractI64 if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if lhs == rhs
                            && let Some(row) = mat_row
                            && can_rewrite(row, 1, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(0),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, 0);
                            }
                            continue;
                        }
                        if let (Some(a), Some(b), Some(row)) =
                            (get_const(lhs, &consts), get_const(rhs, &consts), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let diff = a.wrapping_sub(b);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(diff)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, diff);
                            }
                            continue;
                        }
                        if let Some(c) = get_const(rhs, &consts) {
                            if c == 0
                                && let Some(row) = copy_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if environment.admits_scalar_unsigned_immediate(c)
                                && let Some(row) = sub_imm_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::WrappingSubtractI64Immediate {
                                        immediate: IntegerValue::Unsigned(u128::from(c)),
                                    },
                                    keys.subtract_i64_immediate,
                                    row,
                                    &[lhs, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if is_x86_64
                                && let Ok(offset) = i32::try_from(c.wrapping_neg() as i64)
                                && let Some(row) = add_imm_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::WrappingAddI64Immediate { offset },
                                    keys.add_i64_immediate,
                                    row,
                                    &[lhs, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ByteViewAddress
                        if inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let (Some(&a), Some(&b), Some(row)) =
                            (consts.get(&lhs), consts.get(&rhs), mat_row)
                            && can_rewrite(row, 1, inst)
                        {
                            let sum = a.wrapping_add(b);
                            rewrite(
                                inst,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(sum)),
                                },
                                keys.materialize_i64,
                                row,
                                &[dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                record_const_and_bits(&mut consts, &mut clean_bits, dst, sum);
                            }
                            continue;
                        }
                        let imm_pair = get_const(rhs, &consts)
                            .map(|c| (lhs, c))
                            .or_else(|| get_const(lhs, &consts).map(|c| (rhs, c)));
                        if let Some((base, c)) = imm_pair {
                            if c == 0
                                && let Some(row) = copy_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if arch == target::Architecture::Aarch64
                                && c > 4095
                                && matches!(inst.kind, SelectedInstructionKind::WrappingAddI64)
                                && environment.admits_scalar_unsigned_immediate(c)
                                && let Some(row) = add_imm_row
                                && can_rewrite(row, 2, inst)
                            {
                                // Keep page-sized scalar sums visible as arithmetic to the DAG.
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::WrappingAddI64Immediate {
                                        offset: c as i32,
                                    },
                                    keys.add_i64_immediate,
                                    row,
                                    &[base, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            } else if environment.admits_scalar_unsigned_immediate(c)
                                && let (Some(key), Some(row)) = (ao_key, ao_row)
                                && can_rewrite(row, 2, inst)
                            {
                                let base_lin = linear_offset.get(&base).copied();
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::AddressOffset {
                                        byte_offset: c as u32,
                                    },
                                    key,
                                    row,
                                    &[base, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                if !multi_def_vregs.contains(&dst)
                                    && !multi_def_vregs.contains(&base)
                                {
                                    let (root, base_off) = base_lin.unwrap_or((base, 0));
                                    if let Some(total) = base_off.checked_add(c) {
                                        linear_offset.insert(dst, (root, total));
                                    }
                                }
                                continue;
                            } else if is_x86_64
                                && matches!(inst.kind, SelectedInstructionKind::WrappingAddI64)
                                && let Ok(offset) = i32::try_from(c as i64)
                                && let Some(row) = add_imm_row
                                && can_rewrite(row, 2, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::WrappingAddI64Immediate { offset },
                                    keys.add_i64_immediate,
                                    row,
                                    &[base, dst],
                                );
                                clear_dst_facts(
                                    dst,
                                    &mut consts,
                                    &mut clean_bits,
                                    &mut masked_mod64,
                                    &mut linear_offset,
                                );
                                continue;
                            }
                        }
                        if matches!(inst.kind, SelectedInstructionKind::ByteViewAddress)
                            && !multi_def_vregs.contains(&dst)
                        {
                            // Reassociate `ByteViewAddress(base, idx + C)` into
                            // `AddressOffset(ByteViewAddress(base, idx), C)` when
                            // `ByteViewAddress(base, idx)` is already computed in this block.
                            let reassoc = [(lhs, rhs), (rhs, lhs)].into_iter().find_map(
                                |(ptr_op, idx_op)| {
                                    let &(root_idx, off) = linear_offset.get(&idx_op)?;
                                    let &base_ptr = indexed_bva.get(&(ptr_op, root_idx))?;
                                    Some((base_ptr, off))
                                },
                            );
                            if let Some((base_ptr, off)) = reassoc
                                && is_pure_scalar_provenance(&inst.provenance)
                            {
                                if off == 0
                                    && let Some(row) = copy_row
                                    && can_rewrite(row, 2, inst)
                                {
                                    rewrite(
                                        inst,
                                        SelectedInstructionKind::CopyI64,
                                        keys.copy_i64,
                                        row,
                                        &[base_ptr, dst],
                                    );
                                    clear_dst_facts(
                                        dst,
                                        &mut consts,
                                        &mut clean_bits,
                                        &mut masked_mod64,
                                        &mut linear_offset,
                                    );
                                    continue;
                                } else if environment.admits_scalar_unsigned_immediate(off)
                                    && let (Some(key), Some(row)) = (ao_key, ao_row)
                                    && can_rewrite(row, 2, inst)
                                {
                                    rewrite(
                                        inst,
                                        SelectedInstructionKind::AddressOffset {
                                            byte_offset: off as u32,
                                        },
                                        key,
                                        row,
                                        &[base_ptr, dst],
                                    );
                                    clear_dst_facts(
                                        dst,
                                        &mut consts,
                                        &mut clean_bits,
                                        &mut masked_mod64,
                                        &mut linear_offset,
                                    );
                                    linear_offset.insert(dst, (base_ptr, off));
                                    continue;
                                }
                            }
                            if !multi_def_vregs.contains(&lhs) && !multi_def_vregs.contains(&rhs) {
                                indexed_bva.insert_first((lhs, rhs), dst);
                                indexed_bva.insert_first((rhs, lhs), dst);
                            }
                        }
                    }
                    SelectedInstructionKind::ExactAddI64 {
                        obligation,
                        accepted_fact,
                    } if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        let imm_pair = get_const(rhs, &consts)
                            .map(|c| (lhs, c))
                            .or_else(|| get_const(lhs, &consts).map(|c| (rhs, c)));
                        if let Some((base, c)) = imm_pair
                            && environment.admits_scalar_unsigned_immediate(c)
                            && let Some(row) = add_imm_row
                            && can_rewrite(row, 2, inst)
                        {
                            let base_lin = linear_offset.get(&base).copied();
                            rewrite(
                                inst,
                                SelectedInstructionKind::ExactAddI64Immediate {
                                    immediate: IntegerValue::Unsigned(u128::from(c)),
                                    obligation,
                                    accepted_fact,
                                },
                                keys.add_i64_immediate,
                                row,
                                &[base, dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if !multi_def_vregs.contains(&dst) && !multi_def_vregs.contains(&base) {
                                let (root, base_off) = base_lin.unwrap_or((base, 0));
                                if let Some(total) = base_off.checked_add(c) {
                                    linear_offset.insert(dst, (root, total));
                                }
                            }
                            continue;
                        }
                    }
                    SelectedInstructionKind::ExactSubtractI64 {
                        obligation,
                        accepted_fact,
                    } if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some(c) = get_const(rhs, &consts)
                            && environment.admits_scalar_unsigned_immediate(c)
                            && let Some(row) = sub_imm_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::ExactSubtractI64Immediate {
                                    immediate: IntegerValue::Unsigned(u128::from(c)),
                                    obligation,
                                    accepted_fact,
                                },
                                keys.subtract_i64_immediate,
                                row,
                                &[lhs, dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            continue;
                        }
                    }
                    SelectedInstructionKind::CompareI64 if inst.operands.len() == 2 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        if let Some(c) = get_const(rhs, &consts) {
                            if c == 0
                                && let Some(row) = cmp0_row
                                && can_rewrite(row, 1, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CompareI64Zero,
                                    keys.compare_i64_zero,
                                    row,
                                    &[lhs],
                                );
                                continue;
                            } else if environment.admits_scalar_unsigned_immediate(c)
                                && let Some(row) = cmp_imm_row
                                && can_rewrite(row, 1, inst)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CompareI64Immediate {
                                        immediate: IntegerValue::Unsigned(u128::from(c)),
                                    },
                                    keys.compare_i64_immediate,
                                    row,
                                    &[lhs],
                                );
                                continue;
                            } else if is_x86_64
                                && let Ok(signed_imm) = i32::try_from(c as i64)
                                && let Some(row) = cmp_imm_row
                                && can_rewrite(row, 1, inst)
                            {
                                let immediate = if signed_imm >= 0 {
                                    IntegerValue::Unsigned(u128::from(signed_imm as u64))
                                } else {
                                    IntegerValue::Signed(i128::from(signed_imm))
                                };
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CompareI64Immediate { immediate },
                                    keys.compare_i64_immediate,
                                    row,
                                    &[lhs],
                                );
                                continue;
                            }
                        } else if lhs != rhs
                            && let Some(c) = get_const(lhs, &consts)
                        {
                            if c == 0
                                && let Some(row) = cmp0_row
                                && can_rewrite(row, 1, inst)
                            {
                                pending_commuted_compare = Some((
                                    i_idx,
                                    lhs,
                                    rhs,
                                    SelectedInstructionKind::CompareI64Zero,
                                    keys.compare_i64_zero,
                                    row,
                                ));
                            } else if environment.admits_scalar_unsigned_immediate(c)
                                && let Some(row) = cmp_imm_row
                                && can_rewrite(row, 1, inst)
                            {
                                pending_commuted_compare = Some((
                                    i_idx,
                                    lhs,
                                    rhs,
                                    SelectedInstructionKind::CompareI64Immediate {
                                        immediate: IntegerValue::Unsigned(u128::from(c)),
                                    },
                                    keys.compare_i64_immediate,
                                    row,
                                ));
                            } else if is_x86_64
                                && let Ok(signed_imm) = i32::try_from(c as i64)
                                && let Some(row) = cmp_imm_row
                                && can_rewrite(row, 1, inst)
                            {
                                let immediate = if signed_imm >= 0 {
                                    IntegerValue::Unsigned(u128::from(signed_imm as u64))
                                } else {
                                    IntegerValue::Signed(i128::from(signed_imm))
                                };
                                pending_commuted_compare = Some((
                                    i_idx,
                                    lhs,
                                    rhs,
                                    SelectedInstructionKind::CompareI64Immediate { immediate },
                                    keys.compare_i64_immediate,
                                    row,
                                ));
                            }
                        }
                    }
                    _ => {}
                }
            } else if is_fixed_count_shift {
                let lhs = inst.operands[0].virtual_register;
                let rhs = inst.operands[1].virtual_register;
                let dst = inst.operands[2].virtual_register;
                if let Some(c) = get_const(rhs, &consts) {
                    if c == 0 {
                        if let Some(row) = copy_row
                            && can_rewrite(row, 2, inst)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[lhs, dst],
                            );
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            continue;
                        }
                    } else if (1..=63).contains(&c)
                        && let Some(erow) = ext_row
                        && can_rewrite(erow, 2, inst)
                    {
                        #[allow(
                            clippy::wildcard_enum_match_arm,
                            reason = "guarded by is_fixed_count_shift matching only the six 64-bit shift kinds"
                        )]
                        let imm_kind = match inst.kind {
                            SelectedInstructionKind::WrappingShiftLeftI64
                            | SelectedInstructionKind::ExactShiftLeftI64 { .. } => {
                                Some(SelectedInstructionKind::ShiftLeftI64Immediate {
                                    shift: c as u8,
                                })
                            }
                            SelectedInstructionKind::WrappingShiftRightU64
                            | SelectedInstructionKind::ExactShiftRightU64 { .. } => {
                                Some(SelectedInstructionKind::ShiftRightU64Immediate {
                                    shift: c as u8,
                                })
                            }
                            SelectedInstructionKind::WrappingShiftRightI64
                            | SelectedInstructionKind::ExactShiftRightI64 { .. } => {
                                Some(SelectedInstructionKind::ShiftRightI64Immediate {
                                    shift: c as u8,
                                })
                            }
                            _ => None,
                        };
                        if let Some(new_kind) = imm_kind {
                            let is_shr_u = matches!(
                                new_kind,
                                SelectedInstructionKind::ShiftRightU64Immediate { .. }
                            );
                            rewrite(inst, new_kind, keys.extend_integer_word, erow, &[lhs, dst]);
                            clear_dst_facts(
                                dst,
                                &mut consts,
                                &mut clean_bits,
                                &mut masked_mod64,
                                &mut linear_offset,
                            );
                            if is_shr_u && !multi_def_vregs.contains(&dst) {
                                let out_bits = 64u8.saturating_sub(c as u8);
                                clean_bits.insert(dst, out_bits);
                            }
                            continue;
                        }
                    }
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
                && !inst.operands.iter().any(|o| o.tied_to == Some(1))
            {
                let rhs = inst.operands[1].virtual_register;
                if let Some(&raw_cnt) = masked_mod64
                    .get(&rhs)
                    .or_else(|| global_masked_mod64.get(&rhs))
                    && !multi_def_vregs.contains(&raw_cnt)
                {
                    inst.operands[1].virtual_register = raw_cnt;
                    changed = true;
                    if let Some(&(mask_b, _)) = mask6_defs.get(&rhs)
                        && mask_b == b_idx
                    {
                        folded_mask6_into.insert_first(rhs, (b_idx, i_idx));
                    }
                }
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    consts.remove(&op.virtual_register);
                    clean_bits.remove(&op.virtual_register);
                    masked_mod64.remove(&op.virtual_register);
                    linear_offset.remove(&op.virtual_register);
                }
            }
        }
        if let Some((cmp_idx, lhs_const, rhs, new_kind, new_key, new_row)) =
            pending_commuted_compare
            && commute_branch_for_swapped_compare(
                &mut block.terminator,
                &block.instructions[cmp_idx].implicit_defs,
            )
        {
            let cmp_inst = &mut block.instructions[cmp_idx];
            if const_defs.contains_key(&lhs_const) {
                folded_into.insert_first(lhs_const, (b_idx, cmp_idx));
            }
            cmp_inst.kind = new_kind;
            cmp_inst.constraint = new_key;
            cmp_inst.operands = make_operands(new_row, &[rhs]).into();
            cmp_inst.implicit_uses = (new_row.implicit_uses).as_slice().into();
            cmp_inst.implicit_defs = (new_row.implicit_defs).as_slice().into();
            cmp_inst.clobbers = (new_row.clobbers).as_slice().into();
            changed = true;
        }
    }

    if !folded_into.is_empty() || !folded_mask6_into.is_empty() {
        let used = collect_used_vregs(function);
        let settlements: Vec<(SelectedBlockId, usize)> = function
            .boundary_settlements
            .iter()
            .map(|s| (s.block, s.instruction_index as usize))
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
            let src_prov = &block_insts[src_i].provenance;
            if !src_prov.edges.is_empty() || src_prov.has_any_obligations() {
                return;
            }
            if !src_prov.work.is_empty() {
                if ((src_i + 1)..=cons_i).any(|k| is_work_motion_barrier(&block_insts[k]))
                    || settlements
                        .iter()
                        .any(|&(blk, idx)| blk == block_id && idx >= src_i && idx <= cons_i)
                {
                    return;
                }
                let mut candidate = block_insts[cons_i].provenance.clone();
                merge_provenance_into(&mut candidate, src_prov.clone());
                if !candidate.work_settles_only_claimed_sites() {
                    return;
                }
            }
            let taken = std::mem::take(&mut blocks[src_b].instructions[src_i].provenance);
            merge_provenance_into(&mut blocks[cons_b].instructions[cons_i].provenance, taken);
        };
        for &(const_vreg, (cons_b, cons_i)) in folded_into.sorted_entries() {
            if used.contains(const_vreg.0) || multi_def_vregs.contains(&const_vreg) {
                continue;
            }
            let Some(&(mat_b, mat_i)) = const_defs.get(&const_vreg) else {
                continue;
            };
            transfer_folded_provenance(&mut function.blocks, mat_b, mat_i, cons_b, cons_i);
        }
        for &(mask_vreg, (cons_b, cons_i)) in folded_mask6_into.sorted_entries() {
            if used.contains(mask_vreg.0) || multi_def_vregs.contains(&mask_vreg) {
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
    scratch.indexed_bva = indexed_bva;
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks,
        SelectedFunctionContracts, SelectedInstructionProvenance, SelectedTerminator,
        VirtualRegister,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::TerminalPsiProvenance;

    #[test]
    fn fold_scalar_immediates_clears_masked_mod64_and_guards_work_barriers() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();
        let shl_key = keys
            .for_semantic(selected_instructions::MachineSemanticKind::WrappingShiftLeftI64)
            .unwrap();
        let shl_row = env.constraint(shl_key).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mk_vreg = |id: u32, entry: bool| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: u64_ty,
            origin: if entry {
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                    parameter_index: id as usize,
                }
            } else {
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(id + 50),
                    operand: 0,
                }
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst =
            |id: u32,
             key: RegisterConstraintKey,
             row: &RegisterInstructionConstraint,
             kind: SelectedInstructionKind,
             regs: &[VirtualRegisterId],
             provenance: SelectedInstructionProvenance| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: key,
                operands: make_operands(row, regs).into(),
                implicit_uses: (row.implicit_uses.as_slice()).into(),
                implicit_defs: (row.implicit_defs.as_slice()).into(),
                clobbers: (row.clobbers.as_slice()).into(),
                provenance,
            };
        let wrap = |instructions: Vec<SelectedInstruction>, num_vregs: u32| SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: (0..num_vregs).map(|id| mk_vreg(id, id < 2)).collect(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(99),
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
            }]),
        };

        // Case 1: overwriting `v2` after `BitwiseAndI64Mask { width: 6 }` must clear
        // `masked_mod64[v2]` so a later shift does not read the stale unmasked `v0`.
        let mut stale_mask = wrap(
            vec![
                mk_inst(
                    1,
                    keys.extend_integer_word,
                    ext_row,
                    SelectedInstructionKind::BitwiseAndI64Mask { width: 6 },
                    &[VirtualRegisterId(0), VirtualRegisterId(2)],
                    SelectedInstructionProvenance::default(),
                ),
                mk_inst(
                    2,
                    keys.materialize_i64,
                    mat_row,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(3),
                    },
                    &[VirtualRegisterId(2)],
                    SelectedInstructionProvenance::default(),
                ),
                mk_inst(
                    3,
                    shl_key,
                    shl_row,
                    SelectedInstructionKind::WrappingShiftLeftI64,
                    &[
                        VirtualRegisterId(1),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                    SelectedInstructionProvenance::default(),
                ),
            ],
            4,
        );
        fold_scalar_immediates(&mut stale_mask, &env, &keys, |_| false);
        assert_eq!(
            stale_mask.blocks[0].instructions[2].kind,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
            "overwritten shift count must not reuse stale masked_mod64 source"
        );

        // Case 2: folding a constant across an AtomicFence must not transfer work across it.
        let build_work_test = |with_fence: bool| {
            let op_id = OperationId::new(1).unwrap();
            let mut mat_prov = SelectedInstructionProvenance::default();
            mat_prov.operations.push(op_id);
            mat_prov.work.push(WorkSettlement {
                site: PsiProvenance::Operation(op_id),
                units: 1,
            });
            let mut insts = vec![mk_inst(
                1,
                keys.materialize_i64,
                mat_row,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(4),
                },
                &[VirtualRegisterId(2)],
                mat_prov,
            )];
            if with_fence {
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::AtomicFence,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            insts.push(mk_inst(
                3,
                keys.add_i64,
                add_row,
                SelectedInstructionKind::WrappingAddI64,
                &[
                    VirtualRegisterId(0),
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                ],
                SelectedInstructionProvenance::default(),
            ));
            wrap(insts, 4)
        };

        let mut plain = build_work_test(false);
        fold_scalar_immediates(&mut plain, &env, &keys, |_| false);
        assert!(
            plain.blocks[0].instructions[0].provenance.work.is_empty(),
            "without a barrier, folded constant work should transfer to consumer"
        );
        assert_eq!(plain.blocks[0].instructions[1].provenance.work.len(), 1);

        let mut fenced = build_work_test(true);
        fold_scalar_immediates(&mut fenced, &env, &keys, |_| false);
        assert_eq!(
            fenced.blocks[0].instructions[0].provenance.work.len(),
            1,
            "must not move folded constant work across an AtomicFence barrier"
        );
        assert!(fenced.blocks[0].instructions[2].provenance.work.is_empty());

        // Case 3: intervening trapping op (`ExactRemainderI64`) and `inlined_obligations`
        // must both block transferring folded constant work, and `inlined_obligations`
        // on `MaterializeI64` itself must keep its provenance on the constant definition.
        let mut mat_with_inlined_obl = build_work_test(false);
        mat_with_inlined_obl.blocks[0].instructions[0]
            .provenance
            .push_inlined_obligation(
                MachineId::new(9).unwrap(),
                semantic_vocabulary::ObligationId::new(1).unwrap(),
            );
        fold_scalar_immediates(&mut mat_with_inlined_obl, &env, &keys, |_| false);
        assert_eq!(
            mat_with_inlined_obl.blocks[0].instructions[0]
                .provenance
                .work
                .len(),
            1,
            "MaterializeI64 with inlined_obligations must retain its provenance"
        );
        assert!(
            mat_with_inlined_obl.blocks[0].instructions[1]
                .provenance
                .work
                .is_empty()
        );

        let mut mid_inlined_obl = build_work_test(false);
        let mut barrier_inst = mk_inst(
            2,
            keys.add_i64,
            add_row,
            SelectedInstructionKind::WrappingAddI64,
            &[
                VirtualRegisterId(0),
                VirtualRegisterId(1),
                VirtualRegisterId(1),
            ],
            SelectedInstructionProvenance::default(),
        );
        barrier_inst.provenance.push_inlined_obligation(
            MachineId::new(9).unwrap(),
            semantic_vocabulary::ObligationId::new(1).unwrap(),
        );
        mid_inlined_obl.blocks[0]
            .instructions
            .insert(1, barrier_inst);
        fold_scalar_immediates(&mut mid_inlined_obl, &env, &keys, |_| false);
        assert_eq!(
            mid_inlined_obl.blocks[0].instructions[0]
                .provenance
                .work
                .len(),
            1,
            "must not move folded constant work across an intervening inlined_obligations barrier"
        );
        assert!(
            mid_inlined_obl.blocks[0].instructions[2]
                .provenance
                .work
                .is_empty()
        );

        let mut mid_trap = build_work_test(false);
        let trap_inst = mk_inst(
            2,
            keys.add_i64,
            add_row,
            SelectedInstructionKind::ExactRemainderI64 {
                obligation: semantic_vocabulary::ObligationId::new(2).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [1; 32],
                ),
            },
            &[
                VirtualRegisterId(0),
                VirtualRegisterId(1),
                VirtualRegisterId(1),
            ],
            SelectedInstructionProvenance::default(),
        );
        mid_trap.blocks[0].instructions.insert(1, trap_inst);
        fold_scalar_immediates(&mut mid_trap, &env, &keys, |_| false);
        assert_eq!(
            mid_trap.blocks[0].instructions[0].provenance.work.len(),
            1,
            "must not move folded constant work across a trapping instruction"
        );
        assert!(
            mid_trap.blocks[0].instructions[2]
                .provenance
                .work
                .is_empty()
        );

        // Case 4: rewriting an instruction with non-empty `implicit_defs` must not drop
        // those `implicit_defs` when the replacement row does not define them.
        let mut imp_def_add = build_work_test(false);
        let flag_unit = env.constraint(keys.compare_i64).unwrap().implicit_defs[0];
        imp_def_add.blocks[0].instructions[1]
            .implicit_defs
            .push(flag_unit);
        fold_scalar_immediates(&mut imp_def_add, &env, &keys, |_| false);
        assert_eq!(
            imp_def_add.blocks[0].instructions[1].kind,
            SelectedInstructionKind::WrappingAddI64,
            "must not drop existing implicit_defs when folding WrappingAddI64 to immediate form"
        );

        // Case 5: boundary settlement between MaterializeI64 and consumer blocks work transfer.
        let mut settled = build_work_test(false);
        std::sync::Arc::make_mut(&mut settled.contracts)
            .boundary_settlements
            .push(selected_instructions::SelectedBoundarySettlement {
                block: SelectedBlockId(0),
                instruction_index: 1,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: EdgeId::new(1).unwrap(),
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: ValueId::new(1).unwrap(),
                    },
            });
        fold_scalar_immediates(&mut settled, &env, &keys, |_| false);
        assert_eq!(
            settled.blocks[0].instructions[0].provenance.work.len(),
            1,
            "must not move folded constant work across a boundary settlement"
        );
    }

    #[test]
    fn self_identity_ops_fold_while_trapping_ops_fail_closed() {
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{
            SelectedBlockOrigin, SelectedFunctionContracts, TrappingForm,
            verify_selected_function_invariants,
        };
        use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
        use target::NativeTarget;

        for target in [NativeTarget::windows_x64(), NativeTarget::linux_arm64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let sub_row = env.constraint(keys.subtract_i64).unwrap();
            let ret_row = env.constraint(keys.return_i64).unwrap();
            let gpr = sub_row.operands[0].class;
            let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

            let run_case = |kind: SelectedInstructionKind| {
                let mut function = SelectedFunction {
                    contracts: std::sync::Arc::new(SelectedFunctionContracts {
                        structural_block_parameters: Vec::new(),
                        machine: MachineId::new(1).unwrap(),
                        attachment: None,
                        provenance: Default::default(),
                        structural: None,
                        local_storage_slots: Vec::new(),
                        outgoing_arguments: Vec::new(),
                        calls: Vec::new(),
                        normalized_foreign_calls: Vec::new(),
                        memory_accesses: Vec::new(),
                        boundary_settlements: Vec::new(),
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
                                origin: VirtualRegisterOrigin::InstructionResult {
                                    instruction: SelectedInstructionId(0),
                                    source_value: ValueId::new(2).unwrap(),
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            },
                        ],
                    }),
                    entry_block: SelectedBlockId(0),
                    blocks: SelectedBlocks::from(vec![SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![SelectedInstruction {
                            id: SelectedInstructionId(0),
                            kind,
                            constraint: keys.subtract_i64,
                            operands: (super::cleanup::make_operands(
                                sub_row,
                                &[
                                    VirtualRegisterId(0),
                                    VirtualRegisterId(0),
                                    VirtualRegisterId(1),
                                ],
                            ))
                            .into(),
                            implicit_uses: (sub_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (sub_row.implicit_defs.as_slice()).into(),
                            clobbers: (sub_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        }],
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(1),
                                kind: SelectedInstructionKind::ReturnScalar,
                                constraint: keys.return_i64,
                                operands: (super::cleanup::make_operands(
                                    ret_row,
                                    &[VirtualRegisterId(1)],
                                ))
                                .into(),
                                implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                                clobbers: (ret_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(1).unwrap(),
                        },
                    }]),
                };
                fold_scalar_immediates(&mut function, &env, &keys, |_| false);
                verify_selected_function_invariants(&function).unwrap();
                function.blocks[0].instructions[0].kind
            };

            assert_eq!(
                run_case(SelectedInstructionKind::WrappingSubtractI64),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0)
                },
                "{target:?}: x - x must fold to 0"
            );
            assert_eq!(
                run_case(SelectedInstructionKind::BitwiseXorI64),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0)
                },
                "{target:?}: x ^ x must fold to 0"
            );
            assert_eq!(
                run_case(SelectedInstructionKind::BitwiseAndI64),
                SelectedInstructionKind::CopyI64,
                "{target:?}: x & x must fold to CopyI64"
            );
            assert_eq!(
                run_case(SelectedInstructionKind::BitwiseOrI64),
                SelectedInstructionKind::CopyI64,
                "{target:?}: x | x must fold to CopyI64"
            );
            // Negative twin: trapping integer operations must fail closed.
            let trapping = SelectedInstructionKind::TrappingInteger {
                form: TrappingForm::ALL[0],
            };
            assert_eq!(
                run_case(trapping),
                trapping,
                "{target:?}: trapping integer op must fail closed"
            );
        }
    }

    #[test]
    fn fold_scalar_immediates_commutes_lhs_constant_compare_for_unsigned_and_eq_branches() {
        use selected_instructions::{
            SelectedInstructionKind as Op, SelectedSuccessor, SelectedSuccessorRole,
            SelectedTerminator as Term, verify_selected_function_invariants,
        };
        for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let mat_row = env.constraint(keys.materialize_i64).unwrap();
            let cmp_row = env.constraint(keys.compare_i64).unwrap();
            let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
            let br_row = env.constraint(keys.conditional_branch).unwrap();
            let ret_row = env.constraint(keys.return_unit).unwrap();
            let gpr_class = mat_row.operands[0].class;
            let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

            let mk_succ =
                |block_idx: u32, edge_id: u64, role: SelectedSuccessorRole| SelectedSuccessor {
                    role,
                    psi_edge: Some(EdgeId::new(edge_id).unwrap()),
                    block: SelectedBlockId(block_idx),
                    source_target: BlockId::new(u64::from(block_idx) + 1).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                };
            let mk_branch_inst = |id: u32, kind: Op| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: keys.conditional_branch,
                operands: Default::default(),
                implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                clobbers: (br_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            };
            let mk_ret_block = |block_idx: u32, inst_id: u32, edge_id: u64| SelectedBlock {
                id: SelectedBlockId(block_idx),
                origin: SelectedBlockOrigin::Source(
                    BlockId::new(u64::from(block_idx) + 1).unwrap(),
                ),
                instructions: Vec::new(),
                terminator: Term::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(inst_id),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(edge_id).unwrap(),
                },
            };

            let run_case = |const_val: u64,
                            extra_after_cmp: Option<SelectedInstruction>,
                            terminator: Term| {
                let mut instructions = vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: Op::MaterializeI64 {
                            value: IntegerValue::Unsigned(u128::from(const_val)),
                        },
                        constraint: keys.materialize_i64,
                        operands: (super::cleanup::make_operands(mat_row, &[VirtualRegisterId(1)]))
                            .into(),
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: Op::CompareI64,
                        constraint: keys.compare_i64,
                        operands: (super::cleanup::make_operands(
                            cmp_row,
                            &[VirtualRegisterId(1), VirtualRegisterId(0)],
                        ))
                        .into(),
                        implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                        clobbers: (cmp_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ];
                if let Some(extra) = extra_after_cmp {
                    instructions.push(extra);
                }
                let mut function = SelectedFunction {
                    contracts: Arc::new(SelectedFunctionContracts {
                        structural_block_parameters: Vec::new(),
                        machine: MachineId::new(1).unwrap(),
                        attachment: None,
                        provenance: TerminalPsiProvenance::default(),
                        structural: None,
                        local_storage_slots: Vec::new(),
                        outgoing_arguments: Vec::new(),
                        calls: Vec::new(),
                        normalized_foreign_calls: Vec::new(),
                        memory_accesses: Vec::new(),
                        boundary_settlements: Vec::new(),
                        virtual_registers: vec![
                            VirtualRegister {
                                id: VirtualRegisterId(0),
                                class: gpr_class,
                                scalar_type: u64_ty,
                                origin: VirtualRegisterOrigin::EntryParameter {
                                    source_value: ValueId::new(1).unwrap(),
                                    parameter_index: 0,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            },
                            VirtualRegister {
                                id: VirtualRegisterId(1),
                                class: gpr_class,
                                scalar_type: u64_ty,
                                origin: VirtualRegisterOrigin::InstructionScratch {
                                    instruction: SelectedInstructionId(0),
                                    operand: 0,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            },
                        ],
                    }),
                    entry_block: SelectedBlockId(0),
                    blocks: SelectedBlocks::from(vec![
                        SelectedBlock {
                            id: SelectedBlockId(0),
                            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                            instructions,
                            terminator,
                        },
                        mk_ret_block(1, 20, 10),
                        mk_ret_block(2, 21, 11),
                    ]),
                };
                fold_scalar_immediates(&mut function, &env, &keys, |_| false);
                verify_selected_function_invariants(&function).unwrap();
                (
                    function.blocks[0].instructions[1].clone(),
                    function.blocks[0].terminator.clone(),
                )
            };

            let s1 = mk_succ(1, 2, SelectedSuccessorRole::Semantic);
            let s2 = mk_succ(2, 3, SelectedSuccessorRole::Semantic);

            // Positive 1: 0x32000 < rhs (shifted 12-bit imm on AArch64) -> cmp rhs, #0x32000; b.hi
            let (cmp, term) = run_case(
                0x32000,
                None,
                Term::ConditionalBranchU64LessThan {
                    instruction: mk_branch_inst(2, Op::ConditionalBranchU64LessThan),
                    when_less: s1.clone(),
                    when_not_less: s2.clone(),
                },
            );
            assert_eq!(
                cmp.kind,
                Op::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(0x32000)
                }
            );
            assert_eq!(cmp.operands[0].virtual_register, VirtualRegisterId(0));
            assert!(matches!(
                term,
                Term::ConditionalBranchU64GreaterThan {
                    ref when_greater,
                    ref when_less_or_equal,
                    ..
                } if when_greater.block == SelectedBlockId(1)
                    && when_less_or_equal.block == SelectedBlockId(2)
            ));

            // Positive 2: 0 >= rhs -> cmp rhs, #0; b.ls
            let (cmp, term) = run_case(
                0,
                None,
                Term::ConditionalBranchU64GreaterOrEqual {
                    instruction: mk_branch_inst(2, Op::ConditionalBranchU64GreaterOrEqual),
                    when_not_less: s1.clone(),
                    when_less: s2.clone(),
                },
            );
            assert_eq!(cmp.kind, Op::CompareI64Zero);
            assert!(matches!(
                term,
                Term::ConditionalBranchU64LessOrEqual {
                    ref when_less_or_equal,
                    ref when_greater,
                    ..
                } if when_less_or_equal.block == SelectedBlockId(1)
                    && when_greater.block == SelectedBlockId(2)
            ));

            // Positive 3: 7 <= rhs -> cmp rhs, #7; b.hs
            let (cmp, term) = run_case(
                7,
                None,
                Term::ConditionalBranchU64LessOrEqual {
                    instruction: mk_branch_inst(2, Op::ConditionalBranchU64LessOrEqual),
                    when_less_or_equal: s1.clone(),
                    when_greater: s2.clone(),
                },
            );
            assert_eq!(
                cmp.kind,
                Op::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(7)
                }
            );
            assert!(matches!(
                term,
                Term::ConditionalBranchU64GreaterOrEqual {
                    ref when_not_less,
                    ref when_less,
                    ..
                } if when_not_less.block == SelectedBlockId(1)
                    && when_less.block == SelectedBlockId(2)
            ));

            // Positive 4: 7 > rhs -> cmp rhs, #7; b.lo
            let (cmp, term) = run_case(
                7,
                None,
                Term::ConditionalBranchU64GreaterThan {
                    instruction: mk_branch_inst(2, Op::ConditionalBranchU64GreaterThan),
                    when_greater: s1.clone(),
                    when_less_or_equal: s2.clone(),
                },
            );
            assert_eq!(
                cmp.kind,
                Op::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(7)
                }
            );
            assert!(matches!(
                term,
                Term::ConditionalBranchU64LessThan {
                    ref when_less,
                    ref when_not_less,
                    ..
                } if when_less.block == SelectedBlockId(1)
                    && when_not_less.block == SelectedBlockId(2)
            ));

            // Positive 5: equality branch is symmetric.
            let (cmp, term) = run_case(
                7,
                None,
                Term::ConditionalBranchZero {
                    instruction: mk_branch_inst(2, Op::ConditionalBranchZero),
                    when_zero: s1.clone(),
                    when_nonzero: s2.clone(),
                },
            );
            assert_eq!(
                cmp.kind,
                Op::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(7)
                }
            );
            assert!(matches!(term, Term::ConditionalBranchZero { .. }));

            // Negative 1: signed ordering branch must fail closed.
            let (cmp, term) = run_case(
                7,
                None,
                Term::ConditionalBranchI64LessThan {
                    instruction: mk_branch_inst(2, Op::ConditionalBranchI64LessThan),
                    when_less: s1.clone(),
                    when_not_less: s2.clone(),
                },
            );
            assert_eq!(cmp.kind, Op::CompareI64);
            assert!(matches!(term, Term::ConditionalBranchI64LessThan { .. }));

            // Negative 2: intervening flag-touching instruction must fail closed.
            let clobber = SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: Op::CompareI64Zero,
                constraint: keys.compare_i64_zero,
                operands: (super::cleanup::make_operands(cmp0_row, &[VirtualRegisterId(0)])).into(),
                implicit_uses: (cmp0_row.implicit_uses.as_slice()).into(),
                implicit_defs: (cmp0_row.implicit_defs.as_slice()).into(),
                clobbers: (cmp0_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            };
            let (cmp, term) = run_case(
                7,
                Some(clobber),
                Term::ConditionalBranchU64LessThan {
                    instruction: mk_branch_inst(2, Op::ConditionalBranchU64LessThan),
                    when_less: s1.clone(),
                    when_not_less: s2.clone(),
                },
            );
            assert_eq!(cmp.kind, Op::CompareI64);
            assert!(matches!(term, Term::ConditionalBranchU64LessThan { .. }));

            // Negative 3: CaseDispatchContinuation successor must fail closed.
            let s_case = mk_succ(2, 3, SelectedSuccessorRole::CaseDispatchContinuation);
            let (cmp, term) = run_case(
                7,
                None,
                Term::ConditionalBranchU64LessThan {
                    instruction: mk_branch_inst(2, Op::ConditionalBranchU64LessThan),
                    when_less: s1.clone(),
                    when_not_less: s_case,
                },
            );
            assert_eq!(cmp.kind, Op::CompareI64);
            assert!(matches!(term, Term::ConditionalBranchU64LessThan { .. }));
        }
    }
}
