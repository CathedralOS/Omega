use super::cleanup::{collect_used_vregs, is_pure_scalar_provenance};
use super::*;
use selected_instructions::scratch::StampMap;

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
    fn with_capacity(cap: usize) -> Self {
        Self(StampMap::with_capacity(cap))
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

/// Generation-stamped O(1) set keyed by dense `VirtualRegisterId` with O(1) `remove` and `clear`.
struct VregStampSet(StampMap<()>);

impl VregStampSet {
    #[inline]
    fn with_capacity(cap: usize) -> Self {
        Self(StampMap::with_capacity(cap))
    }

    #[inline]
    fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    fn insert(&mut self, key: VirtualRegisterId) -> bool {
        self.0.insert(key.0, ()).is_none()
    }

    #[inline]
    fn contains(&self, key: &VirtualRegisterId) -> bool {
        self.0.contains_key(key.0)
    }

    #[inline]
    fn remove(&mut self, key: &VirtualRegisterId) -> bool {
        self.0.remove(key.0).is_some()
    }
}

/// Records the first `(block, inst)` site folding a virtual register, with O(1)
/// deduplication via `StampMap` and deterministic sorted iteration.
struct FirstFoldMap {
    seen: StampMap<()>,
    entries: Vec<(VirtualRegisterId, (usize, usize))>,
}

impl FirstFoldMap {
    fn with_capacity(cap: usize) -> Self {
        Self {
            seen: StampMap::with_capacity(cap),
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

    fn into_sorted(mut self) -> Vec<(VirtualRegisterId, (usize, usize))> {
        if !self.entries.is_sorted_by_key(|&(vreg, _)| vreg) {
            self.entries.sort_unstable_by_key(|&(vreg, _)| vreg);
        }
        self.entries
    }
}

/// Reusable per-block `(lhs, rhs) -> dst` cache for `ByteViewAddress` reassociation.
struct BvaCache {
    entries: Vec<((VirtualRegisterId, VirtualRegisterId), VirtualRegisterId)>,
}

impl BvaCache {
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

/// Fold scalar constants and target-specific immediates.
/// - Exact and wrapping products with a signed i32 constant -> x86-64 IMUL
/// - `MultiplyI64` / `WrappingAddI64` / `WrappingSubtractI64` / `ByteViewAddress` on two constants -> `MaterializeI64`
/// - `WrappingAddI64` / `ByteViewAddress` with u12 constant -> `CopyI64` (0) or `AddressOffset`
/// - `WrappingSubtractI64` with u12 constant -> `CopyI64` (0) or `WrappingSubtractI64Immediate`
/// - `ExactAddI64` / `ExactSubtractI64` with u12 constant -> `ExactAddI64Immediate` / `ExactSubtractI64Immediate`
/// - `CompareI64` with 0 or u12 constant -> `CompareI64Zero` / `CompareI64Immediate`
/// - 64-bit register shifts whose count is `BitwiseAndI64Mask { width: 6 }` (`& 63`) -> elide redundant mask
pub(super) fn fold_scalar_immediates(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) {
    let multi_def_vregs = MultiDefLookup(is_multi_def);
    let vreg_cap = function.virtual_registers.len();
    let mat_row = environment.constraint(keys.materialize_i64);
    let copy_row = environment.constraint(keys.copy_i64);
    let ext_row = environment.constraint(keys.extend_integer_word);
    let ao_key = keys.address_offset;
    let ao_row = ao_key.and_then(|k| environment.constraint(k));
    let multiply_immediate_row = keys
        .multiply_i64_immediate
        .and_then(|key| environment.constraint(key));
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

    let is_untied = |row: &RegisterInstructionConstraint, expected_len: usize| -> bool {
        row.operands.len() == expected_len
            && row
                .operands
                .iter()
                .all(|o| o.tied_to.is_none() && o.fixed_view.is_none())
    };
    let mut def_counts: VregStampMap<usize> = VregStampMap::with_capacity(vreg_cap);
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    *def_counts.get_or_insert_with(op.virtual_register, || 0) += 1;
                }
            }
        }
    }
    let mut global_consts: VregStampMap<u64> = VregStampMap::with_capacity(vreg_cap);
    let mut global_masked_mod64: VregStampMap<VirtualRegisterId> =
        VregStampMap::with_capacity(vreg_cap);
    let mut mask6_defs: VregStampMap<(usize, usize)> = VregStampMap::with_capacity(vreg_cap);
    for (b_idx, block) in function.blocks.iter().enumerate() {
        for (i_idx, inst) in block.instructions.iter().enumerate() {
            let has_fixed_or_tied = inst
                .operands
                .iter()
                .any(|o| o.fixed_view.is_some() || o.tied_to.is_some());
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
                    if inst.operands.len() == 2 =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !multi_def_vregs.contains(&dst)
                        && !multi_def_vregs.contains(&src)
                        && def_counts.get(&dst).copied() == Some(1)
                    {
                        global_masked_mod64.insert(dst, src);
                        if inst.provenance.edges.is_empty()
                            && inst.provenance.obligations.is_empty()
                        {
                            mask6_defs.insert(dst, (b_idx, i_idx));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut const_defs: VregStampMap<(usize, usize)> = VregStampMap::with_capacity(vreg_cap);
    let mut folded_into = FirstFoldMap::with_capacity(vreg_cap);
    let mut folded_mask6_into = FirstFoldMap::with_capacity(vreg_cap);

    let mut consts: VregStampMap<u64> = VregStampMap::with_capacity(vreg_cap);
    let mut clean_bits: VregStampMap<u8> = VregStampMap::with_capacity(vreg_cap);
    let mut u8_clean = VregStampSet::with_capacity(vreg_cap);
    let mut u16_clean = VregStampSet::with_capacity(vreg_cap);
    let mut u32_clean = VregStampSet::with_capacity(vreg_cap);
    let mut masked_mod64: VregStampMap<VirtualRegisterId> = VregStampMap::with_capacity(vreg_cap);
    let mut linear_offset: VregStampMap<(VirtualRegisterId, u64)> =
        VregStampMap::with_capacity(vreg_cap);
    let mut indexed_bva = BvaCache::new();

    for (b_idx, block) in function.blocks.iter_mut().enumerate() {
        consts.clear();
        clean_bits.clear();
        u8_clean.clear();
        u16_clean.clear();
        u32_clean.clear();
        masked_mod64.clear();
        linear_offset.clear();
        indexed_bva.clear();
        for (i_idx, inst) in block.instructions.iter_mut().enumerate() {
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
                inst.operands = make_operands(row, vregs);
                inst.implicit_uses = row.implicit_uses.clone();
                inst.implicit_defs = row.implicit_defs.clone();
                inst.clobbers = row.clobbers.clone();
            };
            let has_fixed_or_tied = inst
                .operands
                .iter()
                .any(|o| o.fixed_view.is_some() || o.tied_to.is_some());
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
                            && inst.provenance.obligations.is_empty()
                        {
                            const_defs.insert(dst, (b_idx, i_idx));
                        }
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        if !multi_def_vregs.contains(&dst)
                            && let Some(v) = integer_value_to_u64(value)
                        {
                            consts.insert(dst, v);
                            clean_bits.insert(dst, (64 - v.leading_zeros()) as u8);
                            if v <= 0xff {
                                u8_clean.insert(dst);
                            }
                            if v <= 0xffff {
                                u16_clean.insert(dst);
                            }
                            if v <= 0xffff_ffff {
                                u32_clean.insert(dst);
                            }
                        } else {
                            consts.remove(&dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        if !multi_def_vregs.contains(&dst) {
                            if let Some(&v) = consts.get(&src) {
                                consts.insert(dst, v);
                            } else {
                                consts.remove(&dst);
                            }
                            if let Some(&b) = clean_bits.get(&src) {
                                clean_bits.insert(dst, b);
                            }
                            if let Some(&lin) = linear_offset.get(&src) {
                                linear_offset.insert(dst, lin);
                            } else {
                                linear_offset.remove(&dst);
                            }
                            if let Some(&raw) = masked_mod64.get(&src) {
                                masked_mod64.insert(dst, raw);
                            } else {
                                masked_mod64.remove(&dst);
                            }
                            if u8_clean.contains(&src) {
                                u8_clean.insert(dst);
                            }
                            if u16_clean.contains(&src) {
                                u16_clean.insert(dst);
                            }
                            if u32_clean.contains(&src) {
                                u32_clean.insert(dst);
                            }
                        } else {
                            consts.remove(&dst);
                            linear_offset.remove(&dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let Some(&c) = consts.get(&src)
                            && let Some(row) = mat_row
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                            continue;
                        }
                        if !multi_def_vregs.contains(&dst) && !multi_def_vregs.contains(&src) {
                            let (root, base_off) =
                                linear_offset.get(&src).copied().unwrap_or((src, 0));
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
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let (Some(&c), Some(imm), Some(row)) =
                            (consts.get(&src), integer_value_to_u64(immediate), mat_row)
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                            continue;
                        }
                        if !multi_def_vregs.contains(&dst)
                            && !multi_def_vregs.contains(&src)
                            && let Some(imm) = integer_value_to_u64(immediate)
                        {
                            let (root, base_off) =
                                linear_offset.get(&src).copied().unwrap_or((src, 0));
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
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let (Some(&c), Some(imm), Some(row)) =
                            (consts.get(&src), integer_value_to_u64(immediate), mat_row)
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ShiftRightU64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                        } else if !multi_def_vregs.contains(&dst) {
                            let rem = 64u8.saturating_sub(shift);
                            let src_bits = clean_bits.get(&src).copied().unwrap_or(64);
                            let out_bits = src_bits.saturating_sub(shift).min(rem);
                            clean_bits.insert(dst, out_bits);
                            if out_bits <= 8 {
                                u8_clean.insert(dst);
                            }
                            if out_bits <= 16 {
                                u16_clean.insert(dst);
                            }
                            if out_bits <= 32 {
                                u32_clean.insert(dst);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ShiftRightI64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::RotateRightI64Immediate { shift }
                        if inst.operands.len() == 2 && (1..=63).contains(&shift) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::RotateRightI32Immediate { shift }
                        if inst.operands.len() == 2 && (1..=31).contains(&shift) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                u32_clean.insert(dst);
                            }
                        } else if !multi_def_vregs.contains(&dst) {
                            u32_clean.insert(dst);
                            clean_bits.insert(dst, 32);
                        }
                        continue;
                    }
                    SelectedInstructionKind::WrappingAddI64Immediate { offset }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseAndI64Immediate { mask }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let (Some(c), Some(row)) = (get_const(src, &consts), mat_row)
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                        } else if !multi_def_vregs.contains(&dst) {
                            clean_bits.insert(dst, (64 - mask.leading_zeros()) as u8);
                            if mask <= 0xff {
                                u8_clean.insert(dst);
                            }
                            if mask <= 0xffff {
                                u16_clean.insert(dst);
                            }
                            if mask <= 0xffff_ffff {
                                u32_clean.insert(dst);
                            }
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
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let (Some(c), Some(row)) = (get_const(src, &consts), mat_row)
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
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
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if let (Some(c), Some(row)) = (get_const(src, &consts), mat_row)
                            && is_untied(row, 1)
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
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                        } else if !multi_def_vregs.contains(&dst) {
                            clean_bits.insert(dst, width);
                            if width <= 8 {
                                u8_clean.insert(dst);
                            }
                            if width <= 16 {
                                u16_clean.insert(dst);
                            }
                            if width <= 32 {
                                u32_clean.insert(dst);
                            }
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
                            && is_untied(row, 1)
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
                            consts.remove(&dst);
                            u8_clean.remove(&dst);
                            u16_clean.remove(&dst);
                            u32_clean.remove(&dst);
                            clean_bits.remove(&dst);
                            linear_offset.remove(&dst);
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                            continue;
                        }
                        if clean_bits.get(&src).is_some_and(|&b| b <= width)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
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
                            && is_untied(row, 2)
                        {
                            let zext = match width {
                                8 => SelectedInstructionKind::ZeroExtendU8,
                                16 => SelectedInstructionKind::ZeroExtendU16,
                                _ => SelectedInstructionKind::ZeroExtendU32,
                            };
                            rewrite(inst, zext, keys.copy_i64, row, &[src, dst]);
                        }
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        clean_bits.remove(&dst);
                        linear_offset.remove(&dst);
                        if !multi_def_vregs.contains(&dst) {
                            let out_bits = clean_bits.get(&src).copied().unwrap_or(64).min(width);
                            clean_bits.insert(dst, out_bits);
                            if out_bits <= 8 {
                                u8_clean.insert(dst);
                            }
                            if out_bits <= 16 {
                                u16_clean.insert(dst);
                            }
                            if out_bits <= 32 {
                                u32_clean.insert(dst);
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
                            consts.remove(&dst);
                            clean_bits.remove(&dst);
                            if !multi_def_vregs.contains(&dst) {
                                clean_bits.insert(dst, 8);
                                u8_clean.insert(dst);
                                u16_clean.insert(dst);
                                u32_clean.insert(dst);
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
                            consts.remove(&dst);
                            clean_bits.remove(&dst);
                            u8_clean.remove(&dst);
                            if !multi_def_vregs.contains(&dst) {
                                clean_bits.insert(dst, 16);
                                u16_clean.insert(dst);
                                u32_clean.insert(dst);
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
                            consts.remove(&dst);
                            clean_bits.remove(&dst);
                            u8_clean.remove(&dst);
                            u16_clean.remove(&dst);
                            if !multi_def_vregs.contains(&dst) {
                                clean_bits.insert(dst, 32);
                                u32_clean.insert(dst);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU8 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && is_untied(row, 1)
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
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                u8_clean.insert(dst);
                                u16_clean.insert(dst);
                                u32_clean.insert(dst);
                            }
                            continue;
                        }
                        if u8_clean.contains(&src)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[src, dst],
                            );
                        }
                        consts.remove(&dst);
                        clean_bits.remove(&dst);
                        if !multi_def_vregs.contains(&dst) {
                            clean_bits
                                .insert(dst, clean_bits.get(&src).copied().unwrap_or(8).min(8));
                            u8_clean.insert(dst);
                            u16_clean.insert(dst);
                            u32_clean.insert(dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU16 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && is_untied(row, 1)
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
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                u16_clean.insert(dst);
                                u32_clean.insert(dst);
                            }
                            continue;
                        }
                        if u16_clean.contains(&src)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[src, dst],
                            );
                        }
                        consts.remove(&dst);
                        clean_bits.remove(&dst);
                        u8_clean.remove(&dst);
                        if !multi_def_vregs.contains(&dst) {
                            clean_bits
                                .insert(dst, clean_bits.get(&src).copied().unwrap_or(16).min(16));
                            if u8_clean.contains(&src) {
                                u8_clean.insert(dst);
                            }
                            u16_clean.insert(dst);
                            u32_clean.insert(dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::ZeroExtendU32 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let (Some(&c), Some(row)) = (consts.get(&src), mat_row)
                            && is_untied(row, 1)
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
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                u32_clean.insert(dst);
                            }
                            continue;
                        }
                        if u32_clean.contains(&src)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            rewrite(
                                inst,
                                SelectedInstructionKind::CopyI64,
                                keys.copy_i64,
                                row,
                                &[src, dst],
                            );
                        }
                        consts.remove(&dst);
                        clean_bits.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        if !multi_def_vregs.contains(&dst) {
                            clean_bits
                                .insert(dst, clean_bits.get(&src).copied().unwrap_or(32).min(32));
                            if u8_clean.contains(&src) {
                                u8_clean.insert(dst);
                            }
                            if u16_clean.contains(&src) {
                                u16_clean.insert(dst);
                            }
                            u32_clean.insert(dst);
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        consts.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        masked_mod64.remove(&dst);
                        if !multi_def_vregs.contains(&dst) {
                            if width <= 8 {
                                u8_clean.insert(dst);
                            }
                            if width <= 16 {
                                u16_clean.insert(dst);
                            }
                            if width <= 32 {
                                u32_clean.insert(dst);
                            }
                            if width == 6 && !multi_def_vregs.contains(&src) {
                                masked_mod64.insert(dst, src);
                                if inst.provenance.edges.is_empty()
                                    && inst.provenance.obligations.is_empty()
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
                            && is_untied(row, 1)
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
                            consts.remove(&dst);
                            clean_bits.remove(&dst);
                            u8_clean.remove(&dst);
                            u16_clean.remove(&dst);
                            u32_clean.remove(&dst);
                            masked_mod64.remove(&dst);
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                            continue;
                        }
                        let pair = get_const(rhs, &consts)
                            .map(|c| (lhs, c))
                            .or_else(|| get_const(lhs, &consts).map(|c| (rhs, c)));
                        if let Some((base, c)) = pair
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            if c == 0
                                && let Some(mrow) = mat_row
                                && is_untied(mrow, 1)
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
                                consts.remove(&dst);
                                clean_bits.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                if !multi_def_vregs.contains(&dst) {
                                    consts.insert(dst, 0);
                                    clean_bits.insert(dst, 0);
                                    u8_clean.insert(dst);
                                    u16_clean.insert(dst);
                                    u32_clean.insert(dst);
                                }
                                continue;
                            } else if c == u64::MAX
                                || (c == 0xff && u8_clean.contains(&base))
                                || (c == 0xffff && u16_clean.contains(&base))
                                || (c == 0xffff_ffff && u32_clean.contains(&base))
                                || (c > 0
                                    && c < u64::MAX
                                    && (c & (c + 1)) == 0
                                    && clean_bits
                                        .get(&base)
                                        .is_some_and(|&b| b <= (c + 1).trailing_zeros() as u8))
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
                                && is_untied(erow, 2)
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
                                    masked_mod64.insert(dst, base);
                                    if inst.provenance.edges.is_empty()
                                        && inst.provenance.obligations.is_empty()
                                    {
                                        mask6_defs.insert(dst, (b_idx, i_idx));
                                    }
                                }
                            } else if can_encode_logical_imm(c)
                                && let Some(erow) = ext_row
                                && is_untied(erow, 2)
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
                        consts.remove(&dst);
                        clean_bits.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        if !multi_def_vregs.contains(&dst)
                            && let Some((_, c)) = pair
                        {
                            clean_bits.insert(dst, (64 - c.leading_zeros()) as u8);
                            if c <= 0xff {
                                u8_clean.insert(dst);
                            }
                            if c <= 0xffff {
                                u16_clean.insert(dst);
                            }
                            if c <= 0xffff_ffff {
                                u32_clean.insert(dst);
                            }
                        }
                        continue;
                    }
                    SelectedInstructionKind::BitwiseXorI64 if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let (Some(a), Some(b), Some(row)) =
                            (get_const(lhs, &consts), get_const(rhs, &consts), mat_row)
                            && is_untied(row, 1)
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
                            consts.remove(&dst);
                            clean_bits.remove(&dst);
                            u8_clean.remove(&dst);
                            u16_clean.remove(&dst);
                            u32_clean.remove(&dst);
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                            continue;
                        }
                        let pair = get_const(rhs, &consts)
                            .map(|c| (lhs, c))
                            .or_else(|| get_const(lhs, &consts).map(|c| (rhs, c)));
                        if let Some((base, c)) = pair {
                            if c == 0
                                && let Some(row) = copy_row
                                && is_untied(row, 2)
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
                                && is_untied(erow, 2)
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
                        consts.remove(&dst);
                        clean_bits.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        continue;
                    }
                    SelectedInstructionKind::BitwiseOrI64 if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let (Some(a), Some(b), Some(row)) =
                            (get_const(lhs, &consts), get_const(rhs, &consts), mat_row)
                            && is_untied(row, 1)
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
                            consts.remove(&dst);
                            clean_bits.remove(&dst);
                            u8_clean.remove(&dst);
                            u16_clean.remove(&dst);
                            u32_clean.remove(&dst);
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, val);
                                clean_bits.insert(dst, (64 - val.leading_zeros()) as u8);
                                if val <= 0xff {
                                    u8_clean.insert(dst);
                                }
                                if val <= 0xffff {
                                    u16_clean.insert(dst);
                                }
                                if val <= 0xffff_ffff {
                                    u32_clean.insert(dst);
                                }
                            }
                            continue;
                        }
                        let pair = get_const(rhs, &consts)
                            .map(|c| (lhs, c))
                            .or_else(|| get_const(lhs, &consts).map(|c| (rhs, c)));
                        if let Some((base, c)) = pair {
                            if c == 0
                                && let Some(row) = copy_row
                                && is_untied(row, 2)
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
                                && is_untied(mrow, 1)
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
                                consts.remove(&dst);
                                clean_bits.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                if !multi_def_vregs.contains(&dst) {
                                    consts.insert(dst, u64::MAX);
                                    clean_bits.insert(dst, 64);
                                }
                                continue;
                            } else if can_encode_logical_imm(c)
                                && let Some(erow) = ext_row
                                && is_untied(erow, 2)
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
                        consts.remove(&dst);
                        clean_bits.remove(&dst);
                        u8_clean.remove(&dst);
                        u16_clean.remove(&dst);
                        u32_clean.remove(&dst);
                        continue;
                    }
                    SelectedInstructionKind::WrappingMultiplyI64
                    | SelectedInstructionKind::ExactMultiplyI64 { .. }
                        if inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        let left_constant = get_const(lhs, &consts);
                        let right_constant = get_const(rhs, &consts);
                        if let (Some(a), Some(b), Some(row)) =
                            (left_constant, right_constant, mat_row)
                            && is_untied(row, 1)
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
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, prod);
                            }
                            continue;
                        }
                        let pair = right_constant
                            .map(|factor| (lhs, factor))
                            .or_else(|| left_constant.map(|factor| (rhs, factor)));
                        if let Some((base, factor)) = pair {
                            let replacement = if factor == 1 {
                                copy_row.map(|row| (SelectedInstructionKind::CopyI64, row))
                            } else if factor.is_power_of_two() {
                                ext_row.map(|row| {
                                    (
                                        SelectedInstructionKind::ShiftLeftI64Immediate {
                                            shift: factor.trailing_zeros() as u8,
                                        },
                                        row,
                                    )
                                })
                            } else if let Some(row) = multiply_immediate_row
                                && let Ok(immediate) = i32::try_from(factor as i64)
                            {
                                // IMUL sign-extends the immediate. Unsigned carriers
                                // must reproduce all 64 bits, including the high half.
                                let kind = if let SelectedInstructionKind::ExactMultiplyI64 {
                                    obligation,
                                    accepted_fact,
                                } = inst.kind
                                {
                                    SelectedInstructionKind::ExactMultiplyI64Immediate {
                                        immediate,
                                        obligation,
                                        accepted_fact,
                                    }
                                } else {
                                    SelectedInstructionKind::WrappingMultiplyI64Immediate {
                                        immediate,
                                    }
                                };
                                Some((kind, row))
                            } else {
                                None
                            };
                            if let Some((kind, row)) = replacement
                                && is_untied(row, 2)
                            {
                                rewrite(inst, kind, row.key, row, &[base, dst]);
                                consts.remove(&dst);
                                clean_bits.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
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
                        if let Some(&c) = consts.get(&rhs)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            if c == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                continue;
                            } else if (1..=63).contains(&c)
                                && let Some(erow) = ext_row
                                && is_untied(erow, 2)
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
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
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
                        if let Some(&c) = consts.get(&rhs)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            if c == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                continue;
                            } else if (1..=63).contains(&c)
                                && let Some(erow) = ext_row
                                && is_untied(erow, 2)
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
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                if !multi_def_vregs.contains(&dst) {
                                    let out_bits = 64u8.saturating_sub(c as u8);
                                    clean_bits.insert(dst, out_bits);
                                    if c >= 56 {
                                        u8_clean.insert(dst);
                                    }
                                    if c >= 48 {
                                        u16_clean.insert(dst);
                                    }
                                    if c >= 32 {
                                        u32_clean.insert(dst);
                                    }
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
                        if let Some(&c) = consts.get(&rhs)
                            && let Some(row) = copy_row
                            && is_untied(row, 2)
                        {
                            if c == 0 {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                continue;
                            } else if (1..=63).contains(&c)
                                && let Some(erow) = ext_row
                                && is_untied(erow, 2)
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
                                consts.remove(&dst);
                                u8_clean.remove(&dst);
                                u16_clean.remove(&dst);
                                u32_clean.remove(&dst);
                                continue;
                            }
                        }
                    }
                    SelectedInstructionKind::WrappingSubtractI64 if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let (Some(a), Some(b), Some(row)) =
                            (get_const(lhs, &consts), get_const(rhs, &consts), mat_row)
                            && is_untied(row, 1)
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
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, diff);
                            }
                            continue;
                        }
                        if let Some(c) = get_const(rhs, &consts) {
                            if c == 0
                                && let Some(row) = copy_row
                                && is_untied(row, 2)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[lhs, dst],
                                );
                                consts.remove(&dst);
                                masked_mod64.remove(&dst);
                                continue;
                            } else if environment.admits_scalar_unsigned_immediate(c)
                                && let Some(row) = sub_imm_row
                                && is_untied(row, 2)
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
                                consts.remove(&dst);
                                masked_mod64.remove(&dst);
                                continue;
                            } else if is_x86_64
                                && let Ok(offset) = i32::try_from(c.wrapping_neg() as i64)
                                && let Some(row) = add_imm_row
                                && is_untied(row, 2)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::WrappingAddI64Immediate { offset },
                                    keys.add_i64_immediate,
                                    row,
                                    &[lhs, dst],
                                );
                                consts.remove(&dst);
                                masked_mod64.remove(&dst);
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
                            && is_untied(row, 1)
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
                            if !multi_def_vregs.contains(&dst) {
                                consts.insert(dst, sum);
                            }
                            continue;
                        }
                        let imm_pair = get_const(rhs, &consts)
                            .map(|c| (lhs, c))
                            .or_else(|| get_const(lhs, &consts).map(|c| (rhs, c)));
                        if let Some((base, c)) = imm_pair {
                            if c == 0
                                && let Some(row) = copy_row
                                && is_untied(row, 2)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::CopyI64,
                                    keys.copy_i64,
                                    row,
                                    &[base, dst],
                                );
                                consts.remove(&dst);
                                continue;
                            } else if environment.admits_scalar_unsigned_immediate(c)
                                && let (Some(key), Some(row)) = (ao_key, ao_row)
                                && is_untied(row, 2)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::AddressOffset {
                                        byte_offset: c as u32,
                                    },
                                    key,
                                    row,
                                    &[base, dst],
                                );
                                consts.remove(&dst);
                                if !multi_def_vregs.contains(&dst)
                                    && !multi_def_vregs.contains(&base)
                                {
                                    let (root, base_off) =
                                        linear_offset.get(&base).copied().unwrap_or((base, 0));
                                    if let Some(total) = base_off.checked_add(c) {
                                        linear_offset.insert(dst, (root, total));
                                    }
                                }
                                continue;
                            } else if is_x86_64
                                && matches!(inst.kind, SelectedInstructionKind::WrappingAddI64)
                                && let Ok(offset) = i32::try_from(c as i64)
                                && let Some(row) = add_imm_row
                                && is_untied(row, 2)
                            {
                                rewrite(
                                    inst,
                                    SelectedInstructionKind::WrappingAddI64Immediate { offset },
                                    keys.add_i64_immediate,
                                    row,
                                    &[base, dst],
                                );
                                consts.remove(&dst);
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
                                    && is_untied(row, 2)
                                {
                                    rewrite(
                                        inst,
                                        SelectedInstructionKind::CopyI64,
                                        keys.copy_i64,
                                        row,
                                        &[base_ptr, dst],
                                    );
                                    consts.remove(&dst);
                                    linear_offset.remove(&dst);
                                    continue;
                                } else if environment.admits_scalar_unsigned_immediate(off)
                                    && let (Some(key), Some(row)) = (ao_key, ao_row)
                                    && is_untied(row, 2)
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
                                    consts.remove(&dst);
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
                            && is_untied(row, 2)
                        {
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
                            consts.remove(&dst);
                            if !multi_def_vregs.contains(&dst) && !multi_def_vregs.contains(&base) {
                                let (root, base_off) =
                                    linear_offset.get(&base).copied().unwrap_or((base, 0));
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
                            && is_untied(row, 2)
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
                            consts.remove(&dst);
                            masked_mod64.remove(&dst);
                            continue;
                        }
                    }
                    SelectedInstructionKind::CompareI64 if inst.operands.len() == 2 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        if let Some(c) = get_const(rhs, &consts) {
                            if c == 0
                                && let Some(row) = cmp0_row
                                && is_untied(row, 1)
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
                                && is_untied(row, 1)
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
                                && is_untied(row, 1)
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
                        }
                    }
                    _ => {}
                }
            }
            // Elide redundant `& 63` (`BitwiseAndI64Mask { width: 6 }`) on 64-bit register
            // shift counts: AArch64 `lslv`/`lsrv`/`asrv` and x86-64 64-bit `shl`/`shr`/`sar`
            // already mask the shift count by `& 63` in hardware.
            if matches!(
                inst.kind,
                SelectedInstructionKind::WrappingShiftLeftI64
                    | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                    | SelectedInstructionKind::WrappingShiftRightU64
                    | SelectedInstructionKind::ExactShiftRightU64 { .. }
                    | SelectedInstructionKind::WrappingShiftRightI64
                    | SelectedInstructionKind::ExactShiftRightI64 { .. }
            ) && inst.operands.len() == 3
                && inst.operands[1].tied_to.is_none()
                && !inst.operands.iter().any(|o| o.tied_to == Some(1))
            {
                let rhs = inst.operands[1].virtual_register;
                if let Some(&raw_cnt) = masked_mod64
                    .get(&rhs)
                    .or_else(|| global_masked_mod64.get(&rhs))
                    && !multi_def_vregs.contains(&raw_cnt)
                {
                    inst.operands[1].virtual_register = raw_cnt;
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
                    u8_clean.remove(&op.virtual_register);
                    u16_clean.remove(&op.virtual_register);
                    u32_clean.remove(&op.virtual_register);
                    masked_mod64.remove(&op.virtual_register);
                    linear_offset.remove(&op.virtual_register);
                }
            }
        }
    }

    if !folded_into.is_empty() || !folded_mask6_into.is_empty() {
        let used = collect_used_vregs(function);
        for (const_vreg, (cons_b, cons_i)) in folded_into.into_sorted() {
            if used.contains(const_vreg.0) || multi_def_vregs.contains(&const_vreg) {
                continue;
            }
            let Some(&(mat_b, mat_i)) = const_defs.get(&const_vreg) else {
                continue;
            };
            if mat_b != cons_b || (mat_b, mat_i) == (cons_b, cons_i) {
                continue;
            }
            let (ops, work) = {
                let mat = &mut function.blocks[mat_b].instructions[mat_i];
                if !mat.provenance.edges.is_empty() || !mat.provenance.obligations.is_empty() {
                    continue;
                }
                (
                    std::mem::take(&mut mat.provenance.operations),
                    std::mem::take(&mut mat.provenance.work),
                )
            };
            let cons = &mut function.blocks[cons_b].instructions[cons_i];
            let mut merged_ops = ops;
            merged_ops.extend(std::mem::take(&mut cons.provenance.operations));
            cons.provenance.operations = merged_ops;
            let mut merged_work = work;
            merged_work.extend(std::mem::take(&mut cons.provenance.work));
            cons.provenance.work = merged_work;
        }
        for (mask_vreg, (cons_b, cons_i)) in folded_mask6_into.into_sorted() {
            if used.contains(mask_vreg.0) || multi_def_vregs.contains(&mask_vreg) {
                continue;
            }
            let Some(&(mask_b, mask_i)) = mask6_defs.get(&mask_vreg) else {
                continue;
            };
            if mask_b != cons_b || (mask_b, mask_i) == (cons_b, cons_i) {
                continue;
            }
            let (ops, work) = {
                let mask_inst = &mut function.blocks[mask_b].instructions[mask_i];
                if !mask_inst.provenance.edges.is_empty()
                    || !mask_inst.provenance.obligations.is_empty()
                {
                    continue;
                }
                (
                    std::mem::take(&mut mask_inst.provenance.operations),
                    std::mem::take(&mut mask_inst.provenance.work),
                )
            };
            let cons = &mut function.blocks[cons_b].instructions[cons_i];
            let mut merged_ops = ops;
            merged_ops.extend(std::mem::take(&mut cons.provenance.operations));
            cons.provenance.operations = merged_ops;
            let mut merged_work = work;
            merged_work.extend(std::mem::take(&mut cons.provenance.work));
            cons.provenance.work = merged_work;
        }
    }
}
