// Diamond and triangle if-conversion to `SelectI64` (x86-64 `cmovcc`, AArch64 `csel`) for
// pure, non-trapping, non-memory scalar branches. We fold both SSA join-edge
// bindings and lowered shared-destination writes (requiring identical
// multi-def sets across full diamonds, or a header-defined pre-branch value
// for triangles), splice arm code before any trailing flag-setting compare,
// and rewrite single-predecessor join `BlockParameter`s so chained selections
// like `clip3` collapse into straight-line `cmp` + `csel` sequences.

use super::literal_speculation::LiteralSpeculationSite;
use super::*;
use selected_instructions::scratch::{StampMap, StampSet};
use selected_instructions::{
    SelectI64Condition, SelectedCasePayloadTransport, SelectedStructuralTransport,
};

trait U32Id: Copy {
    fn raw(self) -> u32;
}

impl U32Id for VirtualRegisterId {
    #[inline]
    fn raw(self) -> u32 {
        self.0
    }
}

impl U32Id for SelectedInstructionId {
    #[inline]
    fn raw(self) -> u32 {
        self.0
    }
}

impl U32Id for SelectedBlockId {
    #[inline]
    fn raw(self) -> u32 {
        self.0
    }
}

/// Generation-stamped O(1) map keyed by a `u32`-backed dense ID.
struct DenseIdMap<K, V> {
    inner: StampMap<V>,
    _marker: std::marker::PhantomData<K>,
}

impl<K: U32Id, V> DenseIdMap<K, V> {
    #[inline]
    fn new() -> Self {
        Self {
            inner: StampMap::new(),
            _marker: std::marker::PhantomData,
        }
    }

    #[inline]
    fn with_capacity(cap: usize) -> Self {
        Self {
            inner: StampMap::with_capacity(cap),
            _marker: std::marker::PhantomData,
        }
    }

    #[inline]
    fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.inner.insert(key.raw(), value)
    }

    #[inline]
    fn get(&self, key: &K) -> Option<&V> {
        self.inner.get(key.raw())
    }

    #[inline]
    fn clear(&mut self) {
        self.inner.clear();
    }

    #[inline]
    fn prepare_len(&mut self, len: usize) {
        self.inner.prepare_len(len);
    }

    fn contains_key(&self, key: &K) -> bool {
        self.inner.contains_key(key.raw())
    }

    #[inline]
    fn get_or_insert_with(&mut self, key: K, default: impl FnOnce() -> V) -> &mut V {
        self.inner.get_or_insert_with(key.raw(), default)
    }
}

impl<K: U32Id, V> FromIterator<(K, V)> for DenseIdMap<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        let iter = iter.into_iter();
        let (lower, _) = iter.size_hint();
        let mut map = Self::with_capacity(lower);
        for (k, v) in iter {
            map.insert(k, v);
        }
        map
    }
}

/// Generation-stamped O(1) set keyed by a `u32`-backed dense ID.
struct DenseIdSet<K> {
    inner: StampSet,
    _marker: std::marker::PhantomData<K>,
}

impl<K: U32Id> DenseIdSet<K> {
    #[inline]
    fn new() -> Self {
        Self {
            inner: StampSet::new(),
            _marker: std::marker::PhantomData,
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.inner.clear();
    }

    #[inline]
    fn prepare_len(&mut self, len: usize) {
        self.inner.prepare_len(len);
    }

    fn with_capacity(cap: usize) -> Self {
        Self {
            inner: StampSet::with_capacity(cap),
            _marker: std::marker::PhantomData,
        }
    }

    #[inline]
    fn insert(&mut self, key: K) -> bool {
        self.inner.insert(key.raw())
    }

    #[inline]
    fn contains(&self, key: &K) -> bool {
        self.inner.contains(key.raw())
    }
}

impl<K: U32Id> FromIterator<K> for DenseIdSet<K> {
    fn from_iter<I: IntoIterator<Item = K>>(iter: I) -> Self {
        let iter = iter.into_iter();
        let (lower, _) = iter.size_hint();
        let mut set = Self::with_capacity(lower);
        for k in iter {
            set.insert(k);
        }
        set
    }
}

/// Generation-stamped map backed by a dense value table for O(1) insert,
/// O(1) overwrite, O(1) lookup, `is_empty()`, and `.values()`.
struct TrackedVregMap<V> {
    slot_by_vreg: StampMap<usize>,
    values: Vec<V>,
}

impl<V: Copy> TrackedVregMap<V> {
    #[inline]
    fn new() -> Self {
        Self {
            slot_by_vreg: StampMap::new(),
            values: Vec::new(),
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.slot_by_vreg.clear();
        self.values.clear();
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    #[inline]
    fn insert(&mut self, key: VirtualRegisterId, value: V) {
        if let Some(&slot_index) = self.slot_by_vreg.get(key.0) {
            self.values[slot_index] = value;
        } else {
            let slot_index = self.values.len();
            self.values.push(value);
            self.slot_by_vreg.insert(key.0, slot_index);
        }
    }

    #[inline]
    fn get(&self, key: &VirtualRegisterId) -> Option<&V> {
        self.slot_by_vreg
            .get(key.0)
            .map(|&slot_index| &self.values[slot_index])
    }

    #[inline]
    fn contains_key(&self, key: &VirtualRegisterId) -> bool {
        self.slot_by_vreg.contains_key(key.0)
    }

    #[inline]
    fn values(&self) -> impl Iterator<Item = &V> {
        self.values.iter()
    }
}

const SMALL_VREG_INLINE_CAP: usize = 8;

/// Compact sorted deduplicated set of `VirtualRegisterId`s with inline storage
/// for up to 8 elements (zero heap allocations for all normal if-convert arms).
struct SmallVregSet {
    inline: [VirtualRegisterId; SMALL_VREG_INLINE_CAP],
    inline_len: u8,
    overflow: Vec<VirtualRegisterId>,
}

impl SmallVregSet {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [VirtualRegisterId(0); SMALL_VREG_INLINE_CAP],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn as_slice(&self) -> &[VirtualRegisterId] {
        if !self.overflow.is_empty() {
            &self.overflow
        } else {
            &self.inline[..self.inline_len as usize]
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.as_slice().len()
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.overflow.is_empty() && self.inline_len == 0
    }

    #[inline]
    fn insert(&mut self, v: VirtualRegisterId) {
        if !self.overflow.is_empty() {
            if self.overflow.last().is_none_or(|last| *last < v) {
                self.overflow.push(v);
                return;
            }
            if let Err(pos) = self.overflow.binary_search(&v) {
                self.overflow.insert(pos, v);
            }
            return;
        }
        let len = self.inline_len as usize;
        if len == 0 || self.inline[len - 1] < v {
            if len < SMALL_VREG_INLINE_CAP {
                self.inline[len] = v;
                self.inline_len = (len + 1) as u8;
            } else {
                self.overflow.reserve(SMALL_VREG_INLINE_CAP * 2);
                self.overflow.extend_from_slice(&self.inline);
                self.overflow.push(v);
                self.inline_len = 0;
            }
            return;
        }
        let Err(pos) = self.inline[..len].binary_search(&v) else {
            return;
        };
        if len < SMALL_VREG_INLINE_CAP {
            self.inline.copy_within(pos..len, pos + 1);
            self.inline[pos] = v;
            self.inline_len = (len + 1) as u8;
        } else {
            self.overflow.reserve(SMALL_VREG_INLINE_CAP * 2);
            self.overflow.extend_from_slice(&self.inline[..pos]);
            self.overflow.push(v);
            self.overflow.extend_from_slice(&self.inline[pos..]);
            self.inline_len = 0;
        }
    }

    #[inline]
    fn contains(&self, v: &VirtualRegisterId) -> bool {
        self.as_slice().binary_search(v).is_ok()
    }

    #[inline]
    fn iter(&self) -> std::slice::Iter<'_, VirtualRegisterId> {
        self.as_slice().iter()
    }

    fn extend(&mut self, iter: impl IntoIterator<Item = VirtualRegisterId>) {
        for v in iter {
            self.insert(v);
        }
    }

    /// Returns true if every register in the symmetric difference of `self` and `other`
    /// satisfies `predicate` (zero allocations).
    fn all_symmetric_difference(
        &self,
        other: &Self,
        mut predicate: impl FnMut(VirtualRegisterId) -> bool,
    ) -> bool {
        let a = self.as_slice();
        let b = other.as_slice();
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Less => {
                    if !predicate(a[i]) {
                        return false;
                    }
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    if !predicate(b[j]) {
                        return false;
                    }
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        a[i..].iter().chain(&b[j..]).all(|&v| predicate(v))
    }

    /// Returns true when the symmetric difference of `self` and `other` is non-empty.
    #[inline]
    fn has_symmetric_difference(&self, other: &Self) -> bool {
        self.as_slice() != other.as_slice()
    }
}

impl<'a> IntoIterator for &'a SmallVregSet {
    type Item = &'a VirtualRegisterId;
    type IntoIter = std::slice::Iter<'a, VirtualRegisterId>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Compact inline map for arm-local shared multi-def register remaps.
/// Avoids allocating an `O(max_vreg_id)` stamp table for `<= MAX_SELECTS_PER_DIAMOND` entries.
struct SmallVregRemap {
    inline: [(VirtualRegisterId, VirtualRegisterId); SMALL_VREG_INLINE_CAP],
    inline_len: u8,
    overflow: Vec<(VirtualRegisterId, VirtualRegisterId)>,
}

impl SmallVregRemap {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [(VirtualRegisterId(0), VirtualRegisterId(0)); SMALL_VREG_INLINE_CAP],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn get(&self, key: VirtualRegisterId) -> Option<VirtualRegisterId> {
        let entries = if !self.overflow.is_empty() {
            &self.overflow[..]
        } else {
            &self.inline[..self.inline_len as usize]
        };
        entries.iter().find_map(|&(k, v)| (k == key).then_some(v))
    }

    #[inline]
    fn insert(&mut self, key: VirtualRegisterId, value: VirtualRegisterId) {
        if !self.overflow.is_empty() {
            if let Some((_, existing)) = self.overflow.iter_mut().find(|(k, _)| *k == key) {
                *existing = value;
            } else {
                self.overflow.push((key, value));
            }
            return;
        }
        let len = self.inline_len as usize;
        if let Some((_, existing)) = self.inline[..len].iter_mut().find(|(k, _)| *k == key) {
            *existing = value;
            return;
        }
        if len < SMALL_VREG_INLINE_CAP {
            self.inline[len] = (key, value);
            self.inline_len = (len + 1) as u8;
        } else {
            self.overflow.reserve(SMALL_VREG_INLINE_CAP * 2);
            self.overflow.extend_from_slice(&self.inline);
            self.overflow.push((key, value));
            self.inline_len = 0;
        }
    }
}

const MAX_PER_ARM_INSTS: usize = 6;
const MAX_PER_ARM_NON_COPY: usize = 3;
const MAX_TOTAL_NON_COPY: usize = 4;
const MAX_RETURN_PER_ARM_INSTS: usize = 16;
const MAX_RETURN_PER_ARM_NON_COPY: usize = 12;
const MAX_RETURN_TOTAL_NON_COPY: usize = 14;
const MAX_SELECTS_PER_DIAMOND: usize = 4;

fn local_frame_store_target(
    kind: SelectedInstructionKind,
) -> Option<(LocalStorageSlotId, u32, u8)> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted integer local-frame store recognizer; non-integer stores return None.
    match kind {
        SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, byte_offset, 8)),
        SelectedInstructionKind::Store32Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, byte_offset, 4)),
        SelectedInstructionKind::Store16Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, byte_offset, 2)),
        SelectedInstructionKind::Store8Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, byte_offset, 1)),
        _ => None,
    }
}

fn local_frame_load_matches(
    kind: SelectedInstructionKind,
    slot: LocalStorageSlotId,
    byte_offset: u32,
    width: u8,
    stored_is_bool_01: bool,
) -> bool {
    match (width, kind) {
        (
            8,
            SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(load_slot),
                byte_offset: load_off,
            },
        ) => load_slot == slot && load_off == byte_offset,
        (
            4,
            SelectedInstructionKind::Load32Frame {
                slot: FrameStorageSlotId::Local(load_slot),
                byte_offset: load_off,
            },
        ) if stored_is_bool_01 => load_slot == slot && load_off == byte_offset,
        (
            2,
            SelectedInstructionKind::Load16Frame {
                slot: FrameStorageSlotId::Local(load_slot),
                byte_offset: load_off,
            },
        ) if stored_is_bool_01 => load_slot == slot && load_off == byte_offset,
        (
            1,
            SelectedInstructionKind::Load8Frame {
                slot: FrameStorageSlotId::Local(load_slot),
                byte_offset: load_off,
            },
        ) if stored_is_bool_01 => load_slot == slot && load_off == byte_offset,
        _ => false,
    }
}

fn lookup_const_01(vreg: VirtualRegisterId, inst_slices: &[&[SelectedInstruction]]) -> Option<u8> {
    for slice in inst_slices {
        for inst in *slice {
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Def
                && inst.operands[0].virtual_register == vreg
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && !inst.provenance.has_any_obligations()
            {
                return match value {
                    IntegerValue::Unsigned(0) | IntegerValue::Signed(0) => Some(0),
                    IntegerValue::Unsigned(1) | IntegerValue::Signed(1) => Some(1),
                    IntegerValue::Unsigned(_) | IntegerValue::Signed(_) => None,
                };
            }
        }
    }
    None
}

fn materialize_boolean_for_select(
    cond: SelectI64Condition,
    true_const: Option<u8>,
    false_const: Option<u8>,
) -> Option<SelectedInstructionKind> {
    let eff = match (true_const, false_const) {
        (Some(1), Some(0)) => cond,
        (Some(0), Some(1)) => cond.invert(),
        _ => return None,
    };
    match eff {
        SelectI64Condition::Equal => Some(SelectedInstructionKind::MaterializeBooleanEqual),
        SelectI64Condition::NotEqual => Some(SelectedInstructionKind::MaterializeBooleanNotEqual),
        SelectI64Condition::U64LessThan => {
            Some(SelectedInstructionKind::MaterializeBooleanU64LessThan)
        }
        SelectI64Condition::I64LessThan => {
            Some(SelectedInstructionKind::MaterializeBooleanI64LessThan)
        }
        SelectI64Condition::U64LessOrEqual => {
            Some(SelectedInstructionKind::MaterializeBooleanU64LessOrEqual)
        }
        SelectI64Condition::I64LessOrEqual => {
            Some(SelectedInstructionKind::MaterializeBooleanI64LessOrEqual)
        }
        SelectI64Condition::U64GreaterOrEqual
        | SelectI64Condition::I64GreaterOrEqual
        | SelectI64Condition::U64GreaterThan
        | SelectI64Condition::I64GreaterThan => None,
    }
}

fn is_if_convert_pure_kind(kind: &SelectedInstructionKind) -> bool {
    kind.is_if_convert_pure()
}

fn find_trailing_flag_group_start<'a>(
    header_insts: &[SelectedInstruction],
    nzcv_units: &[register_model::RegisterUnitId],
    arm_insts: impl Iterator<Item = &'a SelectedInstruction>,
) -> Option<usize> {
    if header_insts.is_empty() {
        return None;
    }
    let mut idx = header_insts.len();
    let mut tail_defs = SmallVregSet::new();
    while idx > 0 {
        idx -= 1;
        let inst = &header_insts[idx];
        if is_pure_flag_setter(inst)
            && inst.implicit_uses.is_empty()
            && nzcv_units.iter().all(|u| inst.implicit_defs.contains(u))
        {
            if tail_defs.is_empty() {
                return Some(idx);
            }
            for arm_inst in arm_insts {
                for op in &arm_inst.operands {
                    if op.access != RegisterOperandAccess::Def
                        && tail_defs.contains(&op.virtual_register)
                    {
                        return None;
                    }
                }
            }
            return Some(idx);
        }
        let can_step_past = (is_pure_flag_consumer(&inst.kind)
            || matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::AddressOffset { .. }
            ))
            && inst.implicit_defs.is_empty()
            && inst.clobbers.is_empty();
        if !can_step_past {
            return None;
        }
        for op in &inst.operands {
            if op.access != RegisterOperandAccess::Use {
                tail_defs.insert(op.virtual_register);
            }
        }
    }
    None
}

fn is_pure_flag_setter(inst: &SelectedInstruction) -> bool {
    inst.kind.is_pure_flag_setter()
        && inst
            .operands
            .iter()
            .all(|op| op.access == RegisterOperandAccess::Use)
}

fn is_pure_flag_consumer(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::SelectI64 { .. }
            | SelectedInstructionKind::MaterializeBooleanEqual
            | SelectedInstructionKind::MaterializeBooleanNotEqual
            | SelectedInstructionKind::MaterializeBooleanU64LessThan
            | SelectedInstructionKind::MaterializeBooleanI64LessThan
            | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
    )
}

fn is_pure_flag_updater(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::ConditionalCompareI64 { .. }
            | SelectedInstructionKind::ConditionalCompareI64Immediate { .. }
    )
}

pub(super) fn is_unconditionally_total_imm_shift(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::ShiftLeftI64Immediate { shift }
            | SelectedInstructionKind::ShiftRightU64Immediate { shift }
            | SelectedInstructionKind::ShiftRightI64Immediate { shift }
            if *shift < 64
    )
}

fn successor_is_plain(succ: &selected_instructions::SelectedSuccessor) -> bool {
    succ.structural_case.as_ref().is_none_or(|case| {
        case.cleanup_actions.is_empty()
            && case
                .payloads
                .iter()
                .all(|p| matches!(p.transport, SelectedCasePayloadTransport::Unused))
    }) && succ
        .structural_bindings
        .iter()
        .all(|sb| matches!(sb.transport, SelectedStructuralTransport::Unused))
}

#[derive(Default)]
struct FlagLivenessScratch {
    live_in: Vec<bool>,
    passes: Vec<bool>,
    pending: Vec<usize>,
    pred_counts: Vec<usize>,
    pred_offsets: Vec<usize>,
    pred_sources: Vec<usize>,
}

fn flags_live_on_entry_by_index<'a>(
    blocks: &selected_instructions::SelectedBlocks,
    index_by_id: &DenseIdMap<SelectedBlockId, usize>,
    flag_units: &[register_model::RegisterUnitId],
    scratch: &'a mut FlagLivenessScratch,
) -> &'a [bool] {
    let block_count = blocks.len();
    scratch.live_in.clear();
    scratch.live_in.resize(block_count, false);
    if flag_units.is_empty() || block_count == 0 {
        return &scratch.live_in;
    }
    let touches_flags = |units: &[register_model::RegisterUnitId]| {
        units.iter().any(|unit| flag_units.contains(unit))
    };
    scratch.passes.clear();
    scratch.passes.resize(block_count, false);
    scratch.pending.clear();
    for (idx, block) in blocks.iter().enumerate() {
        let mut reads_before_write = false;
        let mut block_passes = true;
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            if touches_flags(&inst.implicit_uses) {
                reads_before_write = true;
                block_passes = false;
                break;
            }
            if touches_flags(&inst.implicit_defs) || touches_flags(&inst.clobbers) {
                block_passes = false;
                break;
            }
        }
        if block_passes
            && terminator_successors(&block.terminator)
                .iter()
                .any(|succ| index_by_id.get(&succ.block).is_none())
        {
            reads_before_write = true;
            block_passes = false;
        }
        scratch.live_in[idx] = reads_before_write;
        scratch.passes[idx] = block_passes;
        if reads_before_write {
            scratch.pending.push(idx);
        }
    }
    if !scratch.pending.is_empty() {
        // Flat 2-vec CSR predecessor graph (zero per-block heap Vecs).
        scratch.pred_counts.clear();
        scratch.pred_counts.resize(block_count, 0);
        for (idx, block) in blocks.iter().enumerate() {
            if !scratch.passes[idx] {
                continue;
            }
            for succ in terminator_successors(&block.terminator) {
                if let Some(&target) = index_by_id.get(&succ.block) {
                    scratch.pred_counts[target] += 1;
                }
            }
        }
        scratch.pred_offsets.clear();
        scratch.pred_offsets.reserve(block_count + 1);
        let mut total = 0usize;
        for &count in &scratch.pred_counts {
            scratch.pred_offsets.push(total);
            total += count;
        }
        scratch.pred_offsets.push(total);
        scratch.pred_sources.clear();
        scratch.pred_sources.resize(total, 0);
        scratch
            .pred_counts
            .copy_from_slice(&scratch.pred_offsets[..block_count]);
        for (idx, block) in blocks.iter().enumerate() {
            if !scratch.passes[idx] {
                continue;
            }
            for succ in terminator_successors(&block.terminator) {
                if let Some(&target) = index_by_id.get(&succ.block) {
                    let slot = scratch.pred_counts[target];
                    scratch.pred_sources[slot] = idx;
                    scratch.pred_counts[target] = slot + 1;
                }
            }
        }
        while let Some(idx) = scratch.pending.pop() {
            let start = scratch.pred_offsets[idx];
            let end = scratch.pred_offsets[idx + 1];
            for &pred in &scratch.pred_sources[start..end] {
                if !scratch.live_in[pred] {
                    scratch.live_in[pred] = true;
                    scratch.pending.push(pred);
                }
            }
        }
    }
    &scratch.live_in
}

fn work_units(work: &[operation_evidence::provenance::WorkSettlement]) -> u64 {
    work.iter().map(|s| s.units).sum()
}

fn bindings_all_unused(bindings: &[SelectedValueBinding]) -> bool {
    bindings
        .iter()
        .all(|b| b.transport == SelectedValueTransport::Unused)
}

fn count_non_copy(insts: &[SelectedInstruction]) -> usize {
    insts
        .iter()
        .filter(|i| !matches!(i.kind, SelectedInstructionKind::CopyI64))
        .count()
}

fn count_effective_non_copy(insts: &[SelectedInstruction]) -> (usize, usize) {
    let mut non_copy = 0usize;
    let mut ccmp_discount = 0usize;
    for inst in insts {
        if matches!(inst.kind, SelectedInstructionKind::CopyI64) {
            continue;
        }
        non_copy += 1;
        if is_pure_flag_updater(&inst.kind) && ccmp_discount < 4 {
            ccmp_discount += 1;
        }
    }
    (non_copy - ccmp_discount, ccmp_discount)
}

fn is_small_select_chain_immediate(value: IntegerValue) -> bool {
    match value {
        IntegerValue::Signed(raw) => (-65536..=65535).contains(&raw),
        IntegerValue::Unsigned(raw) => {
            raw <= 65535
                || (raw <= u128::from(u64::MAX) && (-65536..=65535).contains(&(raw as u64 as i64)))
        }
    }
}

fn is_pure_select_chain_inst(inst: &SelectedInstruction) -> bool {
    matches!(inst.kind, SelectedInstructionKind::CopyI64)
        || is_pure_flag_setter(inst)
        || is_pure_flag_consumer(&inst.kind)
        || is_pure_flag_updater(&inst.kind)
        || matches!(
            inst.kind,
            SelectedInstructionKind::MaterializeI64 { value }
                if is_small_select_chain_immediate(value)
        )
}

fn arm_instructions_are_safe_with_limits(
    insts: &[SelectedInstruction],
    mem_access_insts: &DenseIdSet<SelectedInstructionId>,
    vreg_info: &DenseIdMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    gpr64_class: RegisterClassId,
    clobberable_flag_units: Option<&[register_model::RegisterUnitId]>,
    max_insts: usize,
    max_non_copy: usize,
    local_flags_defined: &mut bool,
    literal_speculation: Option<&LiteralSpeculationSite<'_, '_>>,
) -> bool {
    let (eff_non_copy, ccmp_discount) = count_effective_non_copy(insts);
    if insts.len() > max_insts + ccmp_discount || eff_non_copy > max_non_copy {
        return false;
    }
    for inst in insts {
        // One narrow decision covers both rejection points below: a proved
        // in-bounds read of a published immutable literal may be speculated.
        let speculative_literal_load = literal_speculation.is_some_and(|site| site.admits(inst));
        if !speculative_literal_load
            && (mem_access_insts.contains(&inst.id)
                || (inst.provenance.has_any_obligations()
                    && !is_unconditionally_total_imm_shift(&inst.kind)))
        {
            return false;
        }
        if is_pure_flag_setter(inst) {
            let Some(flags) = clobberable_flag_units else {
                return false;
            };
            if !inst.implicit_uses.is_empty()
                || inst.implicit_defs.is_empty()
                || !inst.implicit_defs.iter().all(|u| flags.contains(u))
                || !inst.clobbers.iter().all(|u| flags.contains(u))
            {
                return false;
            }
            for op in &inst.operands {
                if op.fixed_view.is_some()
                    || op.tied_to.is_some()
                    || op.early_clobber
                    || op.access != RegisterOperandAccess::Use
                    || vreg_info
                        .get(&op.virtual_register)
                        .is_none_or(|&(class, _)| class != gpr64_class)
                {
                    return false;
                }
            }
            *local_flags_defined = true;
            continue;
        }
        if is_pure_flag_updater(&inst.kind) {
            let Some(flags) = clobberable_flag_units else {
                return false;
            };
            if !*local_flags_defined
                || inst.implicit_uses.is_empty()
                || !inst.implicit_uses.iter().all(|u| flags.contains(u))
                || inst.implicit_defs.is_empty()
                || !inst.implicit_defs.iter().all(|u| flags.contains(u))
                || !inst.clobbers.iter().all(|u| flags.contains(u))
            {
                return false;
            }
            for op in &inst.operands {
                if op.fixed_view.is_some()
                    || op.tied_to.is_some()
                    || op.early_clobber
                    || op.access != RegisterOperandAccess::Use
                    || vreg_info
                        .get(&op.virtual_register)
                        .is_none_or(|&(class, _)| class != gpr64_class)
                {
                    return false;
                }
            }
            *local_flags_defined = true;
            continue;
        }
        if is_pure_flag_consumer(&inst.kind) {
            let Some(flags) = clobberable_flag_units else {
                return false;
            };
            if !*local_flags_defined
                || inst.implicit_uses.is_empty()
                || !inst.implicit_uses.iter().all(|u| flags.contains(u))
                || !inst.implicit_defs.is_empty()
                || !inst.clobbers.iter().all(|u| flags.contains(u))
            {
                return false;
            }
            let mut def_count = 0usize;
            for op in &inst.operands {
                if op.fixed_view.is_some()
                    || op.tied_to.is_some()
                    || (op.access != RegisterOperandAccess::Def && op.early_clobber)
                {
                    return false;
                }
                match op.access {
                    RegisterOperandAccess::Def => {
                        def_count += 1;
                        if vreg_info
                            .get(&op.virtual_register)
                            .is_none_or(|&(class, _)| class != gpr64_class)
                        {
                            return false;
                        }
                    }
                    RegisterOperandAccess::Use => {
                        if vreg_info
                            .get(&op.virtual_register)
                            .is_none_or(|&(class, _)| class != gpr64_class)
                        {
                            return false;
                        }
                    }
                    RegisterOperandAccess::UseDef => return false,
                }
            }
            if def_count != 1 {
                return false;
            }
            if !inst.clobbers.is_empty() {
                *local_flags_defined = false;
            }
            continue;
        }
        if !speculative_literal_load && !is_if_convert_pure_kind(&inst.kind) {
            return false;
        }
        let clobbers_ok = inst.clobbers.is_empty()
            || clobberable_flag_units
                .is_some_and(|flags| inst.clobbers.iter().all(|unit| flags.contains(unit)));
        if !inst.implicit_uses.is_empty() || !inst.implicit_defs.is_empty() || !clobbers_ok {
            return false;
        }
        let mut def_count = 0usize;
        for op in &inst.operands {
            if op.fixed_view.is_some()
                || op.tied_to.is_some()
                || (op.access != RegisterOperandAccess::Def && op.early_clobber)
            {
                return false;
            }
            match op.access {
                RegisterOperandAccess::Def => {
                    def_count += 1;
                    if vreg_info
                        .get(&op.virtual_register)
                        .is_none_or(|&(class, _)| class != gpr64_class)
                    {
                        return false;
                    }
                }
                RegisterOperandAccess::Use => {}
                RegisterOperandAccess::UseDef => return false,
            }
        }
        if def_count != 1 {
            return false;
        }
        if !inst.clobbers.is_empty() {
            *local_flags_defined = false;
        }
    }
    true
}

fn arm_instructions_are_safe(
    insts: &[SelectedInstruction],
    mem_access_insts: &DenseIdSet<SelectedInstructionId>,
    vreg_info: &DenseIdMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    gpr64_class: RegisterClassId,
    clobberable_flag_units: Option<&[register_model::RegisterUnitId]>,
    max_insts: usize,
    max_non_copy: usize,
    literal_speculation: Option<&LiteralSpeculationSite<'_, '_>>,
) -> bool {
    let mut local_flags_defined = false;
    arm_instructions_are_safe_with_limits(
        insts,
        mem_access_insts,
        vreg_info,
        gpr64_class,
        clobberable_flag_units,
        max_insts,
        max_non_copy,
        &mut local_flags_defined,
        literal_speculation,
    )
}

fn collect_arm_mdefs_into(
    insts: &[SelectedInstruction],
    multi_def_vregs: &DenseIdSet<VirtualRegisterId>,
    out: &mut SmallVregSet,
) {
    for inst in insts {
        for op in &inst.operands {
            if op.access == RegisterOperandAccess::Def
                && multi_def_vregs.contains(&op.virtual_register)
            {
                out.insert(op.virtual_register);
            }
        }
    }
}

fn arm_has_mdef(
    insts: &[SelectedInstruction],
    multi_def_vregs: &DenseIdSet<VirtualRegisterId>,
) -> bool {
    insts.iter().any(|inst| {
        inst.operands.iter().any(|op| {
            op.access == RegisterOperandAccess::Def
                && multi_def_vregs.contains(&op.virtual_register)
        })
    })
}

pub(super) fn origin_instruction(origin: VirtualRegisterOrigin) -> Option<SelectedInstructionId> {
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

fn rehome_origin_instruction(
    origin: &mut VirtualRegisterOrigin,
    new_instruction: SelectedInstructionId,
    new_operand: u16,
) {
    match origin {
        VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        } => {
            *instruction = new_instruction;
            *operand = new_operand;
        }
        VirtualRegisterOrigin::StructuralObservation { instruction, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
            *instruction = new_instruction;
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => {}
    }
}

/// Compact zero-allocation summary of which virtual registers cite an
/// instruction as their `VirtualRegisterOrigin`.
#[derive(Clone, Copy)]
enum InstOriginVregs {
    Single(VirtualRegisterId),
    Multiple,
}

impl InstOriginVregs {
    #[inline]
    fn record(&mut self, vreg: VirtualRegisterId) {
        if let Self::Single(existing) = *self
            && existing != vreg
        {
            *self = Self::Multiple;
        }
    }

    #[inline]
    fn has_other_than(self, vreg: VirtualRegisterId) -> bool {
        match self {
            Self::Single(existing) => existing != vreg,
            Self::Multiple => true,
        }
    }
}

/// Stack-allocated arm block chain (holds up to `MAX_ARM_CHAIN_LEN` arm blocks
/// plus one terminal return block for return-diamond lowering).
#[derive(Clone, Copy)]
struct ArmChain {
    blocks: [usize; MAX_ARM_CHAIN_LEN + 1],
    len: usize,
}

impl ArmChain {
    #[inline]
    const fn new() -> Self {
        Self {
            blocks: [0; MAX_ARM_CHAIN_LEN + 1],
            len: 0,
        }
    }

    #[inline]
    fn push(&mut self, block: usize) {
        self.blocks[self.len] = block;
        self.len += 1;
    }
}

impl std::ops::Deref for ArmChain {
    type Target = [usize];

    #[inline]
    fn deref(&self) -> &[usize] {
        &self.blocks[..self.len]
    }
}

impl<'a> IntoIterator for &'a ArmChain {
    type Item = &'a usize;
    type IntoIter = std::slice::Iter<'a, usize>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.blocks[..self.len].iter()
    }
}

/// Rewrites an arm's instructions so that any definition of a shared multi-def
/// destination `d` in `shared_mdefs` writes into a fresh temporary vreg instead
/// (or elides a pure `CopyI64(src -> d)` directly to `src`), returning the
/// rewritten instructions and a map `d -> final_arm_vreg`.
fn lower_arm_shared_defs(
    insts: Vec<SelectedInstruction>,
    shared_mdefs: &SmallVregSet,
    vreg_info: &DenseIdMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    origin_vregs_by_inst: &DenseIdMap<SelectedInstructionId, InstOriginVregs>,
    gpr64_class: RegisterClassId,
    next_vreg_id: &mut u32,
    new_vregs: &mut Vec<VirtualRegister>,
    elided_inst_ids: &mut Vec<SelectedInstructionId>,
    merged_prov: &mut SelectedInstructionProvenance,
) -> (Vec<SelectedInstruction>, SmallVregRemap) {
    let mut remap = SmallVregRemap::new();
    if shared_mdefs.is_empty() {
        return (insts, remap);
    }
    let mut out = Vec::with_capacity(insts.len());

    for mut inst in insts {
        // Rewrite Uses through the arm's current local remap.
        for op in &mut inst.operands {
            if op.access == RegisterOperandAccess::Use
                && let Some(mapped) = remap.get(op.virtual_register)
            {
                op.virtual_register = mapped;
            }
        }
        let def_pos = inst
            .operands
            .iter()
            .position(|op| op.access == RegisterOperandAccess::Def);
        if let Some(dp) = def_pos {
            let def_vreg = inst.operands[dp].virtual_register;
            if shared_mdefs.contains(&def_vreg) {
                // Pure `CopyI64(src -> def_vreg)` just binds `def_vreg -> src` with 0 instructions,
                // provided `src != def_vreg` (so the caller is guaranteed to emit a surviving
                // defining instruction for `def_vreg`) and no other virtual register's origin
                // depends on this instruction id.
                let other_origin_depends = origin_vregs_by_inst
                    .get(&inst.id)
                    .is_some_and(|regs| regs.has_other_than(def_vreg));
                if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                    && inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[0].virtual_register != def_vreg
                    && !shared_mdefs.contains(&inst.operands[0].virtual_register)
                    && !other_origin_depends
                    && inst.implicit_uses.is_empty()
                    && inst.implicit_defs.is_empty()
                    && inst.clobbers.is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.edges.is_empty()
                    && inst.provenance.work_settles_only_claimed_sites()
                {
                    let src = inst.operands[0].virtual_register;
                    elided_inst_ids.push(inst.id);
                    merge_provenance_data(merged_prov, inst.provenance);
                    remap.insert(def_vreg, src);
                    continue;
                }
                let fresh = VirtualRegisterId(*next_vreg_id);
                *next_vreg_id += 1;
                let scalar_type = vreg_info
                    .get(&def_vreg)
                    .map(|&(_, ty)| ty)
                    .expect("shared mdef vreg must exist");
                new_vregs.push(VirtualRegister {
                    id: fresh,
                    scalar_type,
                    class: gpr64_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: inst.id,
                        operand: inst.operands[dp].operand,
                    },
                    entry_fixed_view: None,
                    definition_site: None,
                });
                inst.operands[dp].virtual_register = fresh;
                // `inst` no longer defines `def_vreg`, so if `def_vreg`'s origin
                // pointed here, rehome it to the replacement `SelectI64`/`CopyI64`.
                elided_inst_ids.push(inst.id);
                remap.insert(def_vreg, fresh);
            }
        }
        out.push(inst);
    }

    (out, remap)
}

fn inlined_context_provenance(
    source: &SelectedInstructionProvenance,
) -> SelectedInstructionProvenance {
    let mut provenance = SelectedInstructionProvenance::default();
    if let Some(machine) = source.inlined_machine() {
        provenance.set_inlined_machine(machine);
    }
    let chain = source.inlined_call_chain();
    if !chain.is_empty() {
        provenance.set_inlined_call_chain(chain.to_vec());
    }
    provenance
}

pub(super) fn merge_provenance_data(
    dst: &mut SelectedInstructionProvenance,
    src: SelectedInstructionProvenance,
) {
    let inlined_obligations: Vec<_> = src.inlined_obligations().to_vec();
    let src = src.into_data();
    if src.is_empty() && inlined_obligations.is_empty() {
        return;
    }
    if !inlined_obligations.is_empty() {
        dst.extend_inlined_obligations(inlined_obligations);
    }
    if src.is_empty() {
        return;
    }
    let dst_data = &mut **dst;
    for op in src.operations {
        if !dst_data.operations.contains(&op) {
            dst_data.operations.push(op);
        }
    }
    for val in src.values {
        if !dst_data.values.contains(&val) {
            dst_data.values.push(val);
        }
    }
    for obl in src.obligations {
        if !dst_data.obligations.contains(&obl) {
            dst_data.obligations.push(obl);
        }
    }
    for work in src.work {
        if let Some(existing) = dst_data.work.iter_mut().find(|w| w.site == work.site) {
            existing.units = existing.units.saturating_add(work.units);
        } else {
            dst_data.work.push(work);
        }
    }
    for edge in src.edges {
        if !dst_data.edges.contains(&edge) {
            dst_data.edges.push(edge);
        }
    }
    if dst_data.edges.len() > 1 {
        if !dst_data.edges.is_sorted() {
            dst_data.edges.sort();
        }
        dst_data.edges.dedup();
    }
}

fn extract_conditional_branch(
    terminator: &SelectedTerminator,
) -> Option<(
    &SelectedInstruction,
    SelectI64Condition,
    &selected_instructions::SelectedSuccessor,
    &selected_instructions::SelectedSuccessor,
    Option<VirtualRegisterId>,
)> {
    match terminator {
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero => Some((
            instruction,
            SelectI64Condition::NotEqual,
            when_nonzero,
            when_zero,
            None,
        )),
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
            && instruction.operands.len() == 1
            && instruction.operands[0].access == RegisterOperandAccess::Use
            && instruction.operands[0].fixed_view.is_none()
            && instruction.operands[0].tied_to.is_none()
            && !instruction.operands[0].early_clobber =>
        {
            Some((
                instruction,
                SelectI64Condition::NotEqual,
                when_nonzero,
                when_zero,
                Some(instruction.operands[0].virtual_register),
            ))
        }
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchZero => Some((
            instruction,
            SelectI64Condition::Equal,
            when_zero,
            when_nonzero,
            None,
        )),
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
            && instruction.operands.len() == 1
            && instruction.operands[0].access == RegisterOperandAccess::Use
            && instruction.operands[0].fixed_view.is_none()
            && instruction.operands[0].tied_to.is_none()
            && !instruction.operands[0].early_clobber =>
        {
            Some((
                instruction,
                SelectI64Condition::Equal,
                when_zero,
                when_nonzero,
                Some(instruction.operands[0].virtual_register),
            ))
        }
        SelectedTerminator::ConditionalBranchU64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some((
            instruction,
            SelectI64Condition::U64LessThan,
            when_less,
            when_not_less,
            None,
        )),
        SelectedTerminator::ConditionalBranchI64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some((
            instruction,
            SelectI64Condition::I64LessThan,
            when_less,
            when_not_less,
            None,
        )),
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some((
            instruction,
            SelectI64Condition::U64GreaterOrEqual,
            when_not_less,
            when_less,
            None,
        )),
        SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some((
            instruction,
            SelectI64Condition::I64GreaterOrEqual,
            when_not_less,
            when_less,
            None,
        )),
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            instruction,
            when_less_or_equal,
            when_greater,
        } => Some((
            instruction,
            SelectI64Condition::U64LessOrEqual,
            when_less_or_equal,
            when_greater,
            None,
        )),
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            instruction,
            when_greater,
            when_less_or_equal,
        } => Some((
            instruction,
            SelectI64Condition::U64GreaterThan,
            when_greater,
            when_less_or_equal,
            None,
        )),
        SelectedTerminator::ConditionalBranch { .. }
        | SelectedTerminator::ConditionalBranchZero { .. }
        | SelectedTerminator::Jump { .. }
        | SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => None,
    }
}

fn replace_vreg_uses(
    function: &mut SelectedFunction,
    subst: &TrackedVregMap<VirtualRegisterId>,
    next_value_id: &mut u64,
) {
    if subst.is_empty() {
        return;
    }
    let resolve = |v: VirtualRegisterId| -> VirtualRegisterId { resolve_subst_vreg(subst, v) };
    let resolved_subst_targets = collect_resolved_subst_targets(subst);
    let mut sv_by_vreg: DenseIdMap<VirtualRegisterId, ValueId> =
        DenseIdMap::with_capacity(function.virtual_registers.len());
    for r in &mut function.virtual_registers {
        match r.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::InstructionResult { source_value, .. } => {
                sv_by_vreg.insert(r.id, source_value);
            }
            VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                if resolved_subst_targets.contains(r.id.0) =>
            {
                let sv = alloc_value_id(next_value_id);
                r.origin = VirtualRegisterOrigin::InstructionResult {
                    instruction,
                    source_value: sv,
                };
                sv_by_vreg.insert(r.id, sv);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => {}
        }
    }
    let rewrite_succ = |succ: &mut selected_instructions::SelectedSuccessor| {
        for binding in &mut succ.bindings {
            if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport {
                let resolved = resolve(*argument);
                if resolved != *argument {
                    *argument = resolved;
                    if let Some(&sv) = sv_by_vreg.get(&resolved) {
                        binding.semantic.argument = sv;
                    }
                }
            }
        }
        for sb in &mut succ.structural_bindings {
            match &mut sb.transport {
                selected_instructions::SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Register(r),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Register(r),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::WholeValue {
                    argument: r,
                    ..
                } => {
                    *r = resolve(*r);
                }
                selected_instructions::SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Local(_),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Local(_),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::Unused => {}
            }
        }
        if let Some(case) = &mut succ.structural_case {
            if let selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } =
                &mut case.source
            {
                *pointer = resolve(*pointer);
            }
            for payload in &mut case.payloads {
                if let selected_instructions::SelectedCasePayloadTransport::Registers {
                    argument,
                    ..
                } = &mut payload.transport
                {
                    *argument = resolve(*argument);
                }
            }
        }
    };
    for block in function.blocks.iter_mut() {
        for inst in &mut block.instructions {
            for op in &mut inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def) {
                    op.virtual_register = resolve(op.virtual_register);
                }
            }
        }
        match &mut block.terminator {
            SelectedTerminator::EliminateEmpty { instruction, .. }
            | SelectedTerminator::InvokeNoNormal { instruction, .. }
            | SelectedTerminator::OperationInvokeNoNormal { instruction, .. }
            | SelectedTerminator::OperationTrap { instruction, .. }
            | SelectedTerminator::Crash { instruction, .. }
            | SelectedTerminator::PrivilegeExit { instruction, .. }
            | SelectedTerminator::HostedExitProcess { instruction, .. }
            | SelectedTerminator::Return { instruction, .. }
            | SelectedTerminator::TailCall { instruction, .. } => {
                for op in &mut instruction.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def) {
                        op.virtual_register = resolve(op.virtual_register);
                    }
                }
            }
            SelectedTerminator::Jump {
                instruction,
                successor,
            } => {
                for op in &mut instruction.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def) {
                        op.virtual_register = resolve(op.virtual_register);
                    }
                }
                rewrite_succ(successor);
            }
            SelectedTerminator::ConditionalBranch {
                instruction,
                when_nonzero: s1,
                when_zero: s2,
            }
            | SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_zero: s1,
                when_nonzero: s2,
            }
            | SelectedTerminator::ConditionalBranchU64LessThan {
                instruction,
                when_less: s1,
                when_not_less: s2,
            }
            | SelectedTerminator::ConditionalBranchI64LessThan {
                instruction,
                when_less: s1,
                when_not_less: s2,
            }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction,
                when_not_less: s1,
                when_less: s2,
            }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                instruction,
                when_not_less: s1,
                when_less: s2,
            }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual {
                instruction,
                when_less_or_equal: s1,
                when_greater: s2,
            }
            | SelectedTerminator::ConditionalBranchU64GreaterThan {
                instruction,
                when_greater: s1,
                when_less_or_equal: s2,
            } => {
                for op in &mut instruction.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def) {
                        op.virtual_register = resolve(op.virtual_register);
                    }
                }
                rewrite_succ(s1);
                rewrite_succ(s2);
            }
        }
    }
}

const MAX_ARM_CHAIN_LEN: usize = 4;

/// Follows a linear chain of up to `MAX_ARM_CHAIN_LEN` single-predecessor
/// `Jump` blocks starting from `start_edge`, stopping at the first block that
/// cannot be absorbed into the arm (such as the `Join` block, which has
/// `pred_counts >= 2`). Returns the landed block index, the incoming
/// `SelectedSuccessor` edge into that landed block, and the ordered list of
/// absorbed arm blocks (which are exclusively reachable along this arm and
/// Zero-allocation endpoint lookup mirroring `follow_arm_chain` for the
/// candidate diamond pre-check.
fn follow_arm_chain_endpoint(
    start_edge: &selected_instructions::SelectedSuccessor,
    header_idx: usize,
    entry_idx: usize,
    blocks: &selected_instructions::SelectedBlocks,
    index_by_id: &DenseIdMap<SelectedBlockId, usize>,
    pred_counts: &[usize],
    block_has_params: &DenseIdSet<SelectedBlockId>,
) -> Option<(usize, bool)> {
    let mut cur_edge = start_edge;
    let mut cur_idx = *index_by_id.get(&cur_edge.block)?;
    let mut visited = [usize::MAX; MAX_ARM_CHAIN_LEN];
    let mut total_insts = 0usize;
    let mut convertible = true;
    for visited_len in 0..MAX_ARM_CHAIN_LEN {
        if cur_idx == entry_idx
            || cur_idx == header_idx
            || pred_counts[cur_idx] != 1
            || !bindings_all_unused(&cur_edge.bindings)
            || block_has_params.contains(&blocks[cur_idx].id)
            || visited[..visited_len].contains(&cur_idx)
        {
            break;
        }
        let SelectedTerminator::Jump {
            instruction,
            successor,
        } = &blocks[cur_idx].terminator
        else {
            break;
        };
        if instruction.provenance.has_any_obligations() || !successor_is_plain(successor) {
            break;
        }
        let Some(&next_idx) = index_by_id.get(&successor.block) else {
            break;
        };
        if next_idx == cur_idx {
            break;
        }
        total_insts += blocks[cur_idx].instructions.len();
        if total_insts > MAX_RETURN_PER_ARM_INSTS + 6 {
            convertible = false;
        }
        visited[visited_len] = cur_idx;
        cur_edge = successor;
        cur_idx = next_idx;
    }
    Some((cur_idx, convertible))
}

/// removed on conversion).
fn follow_arm_chain<'a>(
    start_edge: &'a selected_instructions::SelectedSuccessor,
    header_idx: usize,
    entry_idx: usize,
    blocks: &'a selected_instructions::SelectedBlocks,
    index_by_id: &DenseIdMap<SelectedBlockId, usize>,
    pred_counts: &[usize],
    block_has_params: &DenseIdSet<SelectedBlockId>,
    removed: &[bool],
    touched: &[bool],
) -> Option<(
    usize,
    &'a selected_instructions::SelectedSuccessor,
    ArmChain,
)> {
    let mut cur_edge = start_edge;
    let mut cur_idx = *index_by_id.get(&cur_edge.block)?;
    let mut chain = ArmChain::new();
    for _ in 0..MAX_ARM_CHAIN_LEN {
        if cur_idx == entry_idx
            || cur_idx == header_idx
            || removed[cur_idx]
            || touched[cur_idx]
            || pred_counts[cur_idx] != 1
            || !bindings_all_unused(&cur_edge.bindings)
            || block_has_params.contains(&blocks[cur_idx].id)
            || chain.contains(&cur_idx)
        {
            break;
        }
        let SelectedTerminator::Jump {
            instruction,
            successor,
        } = &blocks[cur_idx].terminator
        else {
            break;
        };
        if instruction.provenance.has_any_obligations() || !successor_is_plain(successor) {
            break;
        }
        let Some(&next_idx) = index_by_id.get(&successor.block) else {
            break;
        };
        if next_idx == cur_idx {
            break;
        }
        chain.push(cur_idx);
        cur_edge = successor;
        cur_idx = next_idx;
    }
    Some((cur_idx, cur_edge, chain))
}

/// Evaluate a speculatable return arm under a given guard.
/// Only live-ins may use that block's ranges. An arm-local result has
/// evidence from its own path, which need not hold on the other path.
/// The caller has already checked single definitions and bounded arm size.
fn return_source_on_path(
    instructions: &[SelectedInstruction],
    mut result: VirtualRegisterId,
    path: SelectedBlockId,
    ranges: &selected_instructions::SelectedValueRanges,
) -> VirtualRegisterId {
    use SelectedInstructionKind as Kind;
    let definition = |register| {
        instructions.iter().rev().find(|row| {
            row.operands.iter().any(|operand| {
                operand.access == RegisterOperandAccess::Def && operand.virtual_register == register
            })
        })
    };
    let is_zero = |register| {
        let Some(row) = definition(register) else {
            return ranges
                .range_at_block(register, path)
                .is_some_and(|range| range.min == 0 && range.max == 0);
        };
        // A left shift clears every lower bit. A live-in that fits
        // entirely below that cutoff cannot intersect the shifted word.
        let fits_below = |word, shift: u8| {
            shift < 64
                && definition(word).is_none()
                && ranges
                    .range_at_block(word, path)
                    .is_some_and(|bound| bound.min >= 0 && bound.max < (1i128 << shift))
        };
        if let [left, right, output] = row.operands.as_slice()
            && output.virtual_register == register
        {
            if let Kind::ShiftedAluI64 {
                op: selected_instructions::ShiftedAluOp::BitwiseAnd,
                shift_kind: selected_instructions::ShiftDirection::Left,
                shift,
            } = row.kind
            {
                return fits_below(left.virtual_register, shift);
            }
            if row.kind == Kind::BitwiseAndI64 {
                return [(left, right), (right, left)]
                    .into_iter()
                    .any(|(word, shifted)| {
                        definition(shifted.virtual_register).is_some_and(|producer| {
                            matches!(producer.kind, Kind::ShiftLeftI64Immediate { shift }
                            if fits_below(word.virtual_register, shift))
                        })
                    });
            }
        }
        let [input, output] = row.operands.as_slice() else {
            return false;
        };
        if output.virtual_register != register || definition(input.virtual_register).is_some() {
            return false;
        }
        let incoming_range = || ranges.range_at_block(input.virtual_register, path);
        if let Kind::ShiftRightU64Immediate { shift } = row.kind {
            fits_below(input.virtual_register, shift)
        } else if let Kind::BitwiseAndI64Immediate { mask } = row.kind {
            incoming_range().is_some_and(|range| range.masked_bits_are_zero(i128::from(mask)))
        } else {
            false
        }
    };
    for row in instructions.iter().rev() {
        match (row.kind, row.operands.as_slice()) {
            (Kind::CopyI64, [input, output]) if output.virtual_register == result => {
                result = input.virtual_register;
            }
            (Kind::BitwiseOrI64 | Kind::BitwiseXorI64, [left, right, output])
                if output.virtual_register == result =>
            {
                if is_zero(left.virtual_register) {
                    result = right.virtual_register;
                } else if is_zero(right.virtual_register) {
                    result = left.virtual_register;
                }
            }
            _ => {}
        }
    }
    result
}

/// Runs one pass of diamond/triangle if-conversion to `SelectI64`.
/// Returns `true` if at least one conditional branch was converted.
#[cfg(test)]
pub(super) fn if_convert_diamonds(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) -> bool {
    if_convert_diamonds_with_ranges(function, environment, keys, gpr64_class, None)
}

pub(super) struct IfConvertScratch {
    index_by_id: DenseIdMap<SelectedBlockId, usize>,
    pred_counts: Vec<usize>,
    block_has_params: DenseIdSet<SelectedBlockId>,
    vreg_info: DenseIdMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    origin_vregs_by_inst: DenseIdMap<SelectedInstructionId, InstOriginVregs>,
    use_counts: StampMap<usize>,
    mem_access_insts: DenseIdSet<SelectedInstructionId>,
    obligation_mem_insts: DenseIdSet<SelectedInstructionId>,
    multi_def_vregs: DenseIdSet<VirtualRegisterId>,
    spill_referenced_vregs: DenseIdSet<VirtualRegisterId>,
    structural_used_vregs: DenseIdSet<VirtualRegisterId>,
    removed: Vec<bool>,
    touched: Vec<bool>,
    param_subst: TrackedVregMap<VirtualRegisterId>,
    live_before_branch: DenseIdSet<VirtualRegisterId>,
    removed_mem_insts: Vec<SelectedInstructionId>,
    removed_scratch_vregs: Vec<VirtualRegisterId>,
    flag_liveness: FlagLivenessScratch,
    multi_def_scratch: super::slot_analysis::MultiDefScratch,
}

impl Default for IfConvertScratch {
    fn default() -> Self {
        Self {
            index_by_id: DenseIdMap::new(),
            pred_counts: Vec::new(),
            block_has_params: DenseIdSet::new(),
            vreg_info: DenseIdMap::new(),
            origin_vregs_by_inst: DenseIdMap::new(),
            use_counts: StampMap::new(),
            mem_access_insts: DenseIdSet::new(),
            obligation_mem_insts: DenseIdSet::new(),
            multi_def_vregs: DenseIdSet::new(),
            spill_referenced_vregs: DenseIdSet::new(),
            structural_used_vregs: DenseIdSet::new(),
            removed: Vec::new(),
            touched: Vec::new(),
            param_subst: TrackedVregMap::new(),
            live_before_branch: DenseIdSet::new(),
            removed_mem_insts: Vec::new(),
            removed_scratch_vregs: Vec::new(),
            flag_liveness: FlagLivenessScratch::default(),
            multi_def_scratch: super::slot_analysis::MultiDefScratch::default(),
        }
    }
}

pub(super) fn if_convert_diamonds_with_publication(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    publication: Option<&target_vocabulary::NativePublicationFacts>,
    scratch: &mut IfConvertScratch,
) -> bool {
    if_convert_diamonds_with_evidence_and_scratch(
        function,
        environment,
        keys,
        gpr64_class,
        None,
        publication,
        scratch,
    )
}

#[cfg(test)]
pub(super) fn if_convert_diamonds_with_ranges(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    ranges: Option<&selected_instructions::SelectedValueRanges>,
) -> bool {
    if_convert_diamonds_with_evidence(function, environment, keys, gpr64_class, ranges, None)
}

/// `publication` enables speculation of proved in-bounds published-literal
/// loads; see `literal_speculation.rs`.
#[cfg(test)]
pub(super) fn if_convert_diamonds_with_evidence(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    ranges: Option<&selected_instructions::SelectedValueRanges>,
    publication: Option<&target_vocabulary::NativePublicationFacts>,
) -> bool {
    let mut scratch = IfConvertScratch::default();
    if_convert_diamonds_with_evidence_and_scratch(
        function,
        environment,
        keys,
        gpr64_class,
        ranges,
        publication,
        &mut scratch,
    )
}

pub(super) fn if_convert_diamonds_with_evidence_and_scratch(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    ranges: Option<&selected_instructions::SelectedValueRanges>,
    publication: Option<&target_vocabulary::NativePublicationFacts>,
    scratch: &mut IfConvertScratch,
) -> bool {
    if function.blocks.len() < 2
        || !function
            .blocks
            .iter()
            .any(|block| extract_conditional_branch(&block.terminator).is_some())
    {
        return false;
    }
    let literal_policy =
        publication.map(|facts| literal_speculation::LiteralSpeculation::new(facts, ranges));
    let Some(select_key) = keys.select_i64 else {
        return false;
    };
    let Some(select_row) = environment.constraint(select_key) else {
        return false;
    };
    let Some(jump_row) = environment.constraint(keys.jump) else {
        return false;
    };
    if select_row.operands.len() != 3
        || select_row.operands[0].access != RegisterOperandAccess::Use
        || select_row.operands[1].access != RegisterOperandAccess::Use
        || select_row.operands[2].access != RegisterOperandAccess::Def
        || select_row.operands[0].class != gpr64_class
        || select_row.operands[1].class != gpr64_class
        || select_row.operands[2].class != gpr64_class
        || select_row
            .operands
            .iter()
            .any(|op| op.fixed_view.is_some() || op.tied_to.is_some() || op.early_clobber)
        || !select_row.implicit_defs.is_empty()
        || !select_row.clobbers.is_empty()
        || !jump_row.operands.is_empty()
    {
        return false;
    }
    let nzcv_units = select_row.implicit_uses.as_slice();
    let mat_bool_supported = environment
        .constraint(keys.materialize_boolean)
        .is_some_and(|row| {
            row.operands.len() == 1
                && row.operands[0].access == RegisterOperandAccess::Def
                && row.operands[0].class == gpr64_class
                && row.operands[0].fixed_view.is_none()
                && row.operands[0].tied_to.is_none()
                && !row.operands[0].early_clobber
                && row.implicit_uses.as_slice() == nzcv_units
                && row.implicit_defs.is_empty()
                && row.clobbers.is_empty()
        });
    let cmp0_row = environment.constraint(keys.compare_i64_zero).filter(|row| {
        row.operands.len() == 1
            && row.operands[0].access == RegisterOperandAccess::Use
            && row.operands[0].class == gpr64_class
            && row.operands[0].fixed_view.is_none()
            && row.operands[0].tied_to.is_none()
            && !row.operands[0].early_clobber
            && row.implicit_uses.is_empty()
            && nzcv_units.iter().all(|u| row.implicit_defs.contains(u))
    });
    let jump_implicit_uses = jump_row.implicit_uses.as_slice();
    let jump_implicit_defs = jump_row.implicit_defs.as_slice();
    let jump_clobbers = jump_row.clobbers.as_slice();

    let entry_idx = function.block_index(function.entry_block).unwrap_or(0);
    let block_count = function.blocks.len();
    let index_by_id = &mut scratch.index_by_id;
    index_by_id.clear();
    index_by_id.prepare_len(block_count);
    for (i, b) in function.blocks.iter().enumerate() {
        index_by_id.insert(b.id, i);
    }
    let pred_counts = &mut scratch.pred_counts;
    pred_counts.clear();
    pred_counts.resize(block_count, 0usize);
    for block in function.blocks.iter() {
        for succ in terminator_successors(&block.terminator) {
            if let Some(&dst) = index_by_id.get(&succ.block) {
                pred_counts[dst] += 1;
            }
        }
    }

    let block_has_params = &mut scratch.block_has_params;
    block_has_params.clear();
    block_has_params.prepare_len(block_count);
    for r in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = r.origin {
            block_has_params.insert(block);
        }
    }

    // Fast CFG pre-check: avoid allocating vreg/use/memory/flag-liveness tables
    // unless at least one conditional branch has a diamond or return-diamond shape.
    let has_candidate_diamond = (0..function.blocks.len()).any(|header_idx| {
        let Some((branch_inst, _, taken, fallthrough, zero_cmp_vreg)) =
            extract_conditional_branch(&function.blocks[header_idx].terminator)
        else {
            return false;
        };
        let cond_flags_ok = match zero_cmp_vreg {
            None => nzcv_units
                .iter()
                .all(|u| branch_inst.implicit_uses.contains(u)),
            Some(_) => cmp0_row.is_some(),
        };
        if !cond_flags_ok
            || branch_inst.provenance.has_any_obligations()
            || !successor_is_plain(taken)
            || !successor_is_plain(fallthrough)
        {
            return false;
        }
        let Some((join_idx, then_ok)) = follow_arm_chain_endpoint(
            taken,
            header_idx,
            entry_idx,
            &function.blocks,
            index_by_id,
            pred_counts,
            block_has_params,
        ) else {
            return false;
        };
        if !then_ok {
            return false;
        }
        let Some((else_join_idx, else_ok)) = follow_arm_chain_endpoint(
            fallthrough,
            header_idx,
            entry_idx,
            &function.blocks,
            index_by_id,
            pred_counts,
            block_has_params,
        ) else {
            return false;
        };
        if !else_ok {
            return false;
        }
        join_idx == else_join_idx
            || (matches!(
                function.blocks[join_idx].terminator,
                SelectedTerminator::Return { .. }
            ) && matches!(
                function.blocks[else_join_idx].terminator,
                SelectedTerminator::Return { .. }
            ))
    });
    if !has_candidate_diamond {
        return false;
    }

    let vreg_count = function.virtual_registers.len();
    let vreg_info = &mut scratch.vreg_info;
    vreg_info.clear();
    vreg_info.prepare_len(vreg_count);
    let origin_vregs_by_inst = &mut scratch.origin_vregs_by_inst;
    origin_vregs_by_inst.clear();
    let spill_referenced_vregs = &mut scratch.spill_referenced_vregs;
    spill_referenced_vregs.clear();
    spill_referenced_vregs.prepare_len(vreg_count);
    // Single pass over `virtual_registers` populates `vreg_info`, `origin_vregs_by_inst`, and `spill_referenced_vregs`.
    let mut next_vreg_id = 0u32;
    for r in &function.virtual_registers {
        next_vreg_id = next_vreg_id.max(r.id.0);
        vreg_info.insert(r.id, (r.class, r.scalar_type));
        if let Some(inst_id) = origin_instruction(r.origin) {
            origin_vregs_by_inst
                .get_or_insert_with(inst_id, || InstOriginVregs::Single(r.id))
                .record(r.id);
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = r.origin {
            spill_referenced_vregs.insert(register);
        }
    }
    next_vreg_id = next_vreg_id.saturating_add(1);
    let use_counts = &mut scratch.use_counts;
    use_counts.clear();
    use_counts.prepare_len(vreg_count);
    cleanup::collect_vreg_use_counts_into(function, use_counts);
    let mem_access_insts = &mut scratch.mem_access_insts;
    mem_access_insts.clear();
    let obligation_mem_insts = &mut scratch.obligation_mem_insts;
    obligation_mem_insts.clear();
    // Single pass over `memory_accesses` populates all three memory/spill sets.
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction);
        if super::is_obligation_memory_role(&access.role) {
            obligation_mem_insts.insert(access.instruction);
        }
        if let Some(register) = super::strength_reduce::spill_register_of_memory_access(access.role)
        {
            spill_referenced_vregs.insert(register);
        }
    }
    let multi_def_vregs = &mut scratch.multi_def_vregs;
    multi_def_vregs.clear();
    multi_def_vregs.prepare_len(vreg_count);
    super::slot_analysis::visit_multi_def_vregs_with_scratch(
        function,
        &mut scratch.multi_def_scratch,
        |vreg| {
            multi_def_vregs.insert(vreg);
        },
    );
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            spill_referenced_vregs.insert(register);
        }
    }
    let structural_used_vregs = &mut scratch.structural_used_vregs;
    structural_used_vregs.clear();
    structural_used_vregs.prepare_len(vreg_count);
    for block in function.blocks.iter() {
        for succ in terminator_successors(&block.terminator) {
            for sb in &succ.structural_bindings {
                match sb.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(r),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(r),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument: r,
                        ..
                    } => {
                        structural_used_vregs.insert(r);
                    }
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Local(_),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Local(_),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    pointer, ..
                } = case.source
                {
                    structural_used_vregs.insert(pointer);
                }
                for payload in &case.payloads {
                    if let selected_instructions::SelectedCasePayloadTransport::Registers {
                        argument,
                        ..
                    } = payload.transport
                    {
                        structural_used_vregs.insert(argument);
                    }
                }
            }
        }
    }

    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions
                .iter()
                .map(|i| i.id.0)
                .chain(std::iter::once(terminator_instruction(&b.terminator).id.0))
        })
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut next_value_id = max_used_value_id(function).saturating_add(1);

    let removed = &mut scratch.removed;
    removed.clear();
    removed.resize(block_count, false);
    let touched = &mut scratch.touched;
    touched.clear();
    touched.resize(block_count, false);
    let flags_live_on_entry = flags_live_on_entry_by_index(
        &function.blocks,
        index_by_id,
        nzcv_units,
        &mut scratch.flag_liveness,
    );
    let param_subst = &mut scratch.param_subst;
    param_subst.clear();
    let live_before_branch = &mut scratch.live_before_branch;
    live_before_branch.clear();
    live_before_branch.prepare_len(vreg_count);
    let removed_mem_insts = &mut scratch.removed_mem_insts;
    removed_mem_insts.clear();
    let removed_scratch_vregs = &mut scratch.removed_scratch_vregs;
    removed_scratch_vregs.clear();
    let mut changed = false;

    for header_idx in 0..function.blocks.len() {
        if removed[header_idx] || touched[header_idx] {
            continue;
        }
        let Some((branch_inst, cond, taken, fallthrough, zero_cmp_vreg)) =
            extract_conditional_branch(&function.blocks[header_idx].terminator)
        else {
            continue;
        };
        let cond_flags_ok = match zero_cmp_vreg {
            None => nzcv_units
                .iter()
                .all(|u| branch_inst.implicit_uses.contains(u)),
            Some(cond_vreg) => {
                cmp0_row.is_some()
                    && vreg_info
                        .get(&cond_vreg)
                        .is_some_and(|&(class, _)| class == gpr64_class)
            }
        };
        if !cond_flags_ok
            || branch_inst.provenance.has_any_obligations()
            || !successor_is_plain(taken)
            || !successor_is_plain(fallthrough)
        {
            continue;
        }
        let Some((join_idx, then_join_succ, then_blocks)) = follow_arm_chain(
            taken,
            header_idx,
            entry_idx,
            &function.blocks,
            index_by_id,
            pred_counts,
            block_has_params,
            removed,
            touched,
        ) else {
            continue;
        };
        let Some((else_join_idx, else_join_succ, else_blocks)) = follow_arm_chain(
            fallthrough,
            header_idx,
            entry_idx,
            &function.blocks,
            index_by_id,
            pred_counts,
            block_has_params,
            removed,
            touched,
        ) else {
            continue;
        };
        if join_idx != else_join_idx {
            // Return-diamond if-conversion: both arms terminate in distinct
            // single-predecessor `Return` blocks with compatible GPR return
            // contracts (e.g., short-circuit boolean predicates `b == c1 || b == c2`).
            if join_idx == entry_idx
                || else_join_idx == entry_idx
                || join_idx == header_idx
                || else_join_idx == header_idx
                || removed[join_idx]
                || removed[else_join_idx]
                || touched[join_idx]
                || touched[else_join_idx]
                || pred_counts[join_idx] != 1
                || pred_counts[else_join_idx] != 1
                || then_blocks.contains(&join_idx)
                || then_blocks.contains(&else_join_idx)
                || else_blocks.contains(&join_idx)
                || else_blocks.contains(&else_join_idx)
                || then_blocks.iter().any(|b| else_blocks.contains(b))
                || block_has_params.contains(&function.blocks[join_idx].id)
                || block_has_params.contains(&function.blocks[else_join_idx].id)
                || !bindings_all_unused(&then_join_succ.bindings)
                || !bindings_all_unused(&else_join_succ.bindings)
            {
                continue;
            }
            let (
                SelectedTerminator::Return {
                    instruction: ret_t_ref,
                    psi_return_edge: ret_t_edge,
                },
                SelectedTerminator::Return {
                    instruction: ret_e_ref,
                    ..
                },
            ) = (
                &function.blocks[join_idx].terminator,
                &function.blocks[else_join_idx].terminator,
            )
            else {
                continue;
            };
            if ret_t_ref.kind != ret_e_ref.kind
                || ret_t_ref.constraint != ret_e_ref.constraint
                || ret_t_ref.implicit_uses != ret_e_ref.implicit_uses
                || ret_t_ref.implicit_defs != ret_e_ref.implicit_defs
                || ret_t_ref.clobbers != ret_e_ref.clobbers
                || ret_t_ref.operands.len() != ret_e_ref.operands.len()
                || ret_t_ref.operands.len() > 1
                || ret_t_ref.provenance.has_any_obligations()
                || ret_e_ref.provenance.has_any_obligations()
            {
                continue;
            }
            let ret_val_pair: Option<(VirtualRegisterId, VirtualRegisterId, ScalarType)> =
                if ret_t_ref.operands.len() == 1 {
                    let op_t = &ret_t_ref.operands[0];
                    let op_e = &ret_e_ref.operands[0];
                    if op_t.access != RegisterOperandAccess::Use
                        || op_e.access != RegisterOperandAccess::Use
                        || op_t.class != gpr64_class
                        || op_e.class != gpr64_class
                        || op_t.fixed_view != op_e.fixed_view
                        || op_t.tied_to.is_some()
                        || op_e.tied_to.is_some()
                        || op_t.early_clobber
                        || op_e.early_clobber
                    {
                        continue;
                    }
                    let Some(&(c_t, ty_t)) = vreg_info.get(&op_t.virtual_register) else {
                        continue;
                    };
                    let Some(&(c_e, ty_e)) = vreg_info.get(&op_e.virtual_register) else {
                        continue;
                    };
                    if c_t != gpr64_class || c_e != gpr64_class || ty_t != ty_e {
                        continue;
                    }
                    Some((op_t.virtual_register, op_e.virtual_register, ty_t))
                } else {
                    None
                };

            let mut full_then = then_blocks;
            full_then.push(join_idx);
            let mut full_else = else_blocks;
            full_else.push(else_join_idx);

            let then_inst_total: usize = full_then
                .iter()
                .map(|&idx| function.blocks[idx].instructions.len())
                .sum();
            let else_inst_total: usize = full_else
                .iter()
                .map(|&idx| function.blocks[idx].instructions.len())
                .sum();
            let then_nc: usize = full_then
                .iter()
                .map(|&idx| count_non_copy(&function.blocks[idx].instructions))
                .sum();
            let else_nc: usize = full_else
                .iter()
                .map(|&idx| count_non_copy(&function.blocks[idx].instructions))
                .sum();
            let budget_ok = then_inst_total <= MAX_RETURN_PER_ARM_INSTS
                && else_inst_total <= MAX_RETURN_PER_ARM_INSTS
                && then_nc <= MAX_RETURN_PER_ARM_NON_COPY
                && else_nc <= MAX_RETURN_PER_ARM_NON_COPY
                && (then_nc + else_nc <= MAX_TOTAL_NON_COPY
                    || (then_nc.min(else_nc) <= 2
                        && then_nc + else_nc <= MAX_RETURN_TOTAL_NON_COPY));
            if !budget_ok {
                continue;
            }

            let has_settlement_in_return_arms = !function.boundary_settlements.is_empty()
                && function.boundary_settlements.iter().any(|s| {
                    full_then
                        .iter()
                        .chain(full_else.iter())
                        .any(|&idx| function.blocks[idx].id == s.block)
                });
            if has_settlement_in_return_arms {
                continue;
            }

            // Every edge work settlement we merge from `taken` or intermediate
            // `then` jump edges onto `ret_inst.provenance` must settle that
            // edge's own `psi_edge` so `work_settles_only_claimed_sites()` holds.
            let edge_work_claims_own_edge =
                |edge: &selected_instructions::SelectedSuccessor| -> bool {
                    edge.work.is_empty()
                        || edge.psi_edge.is_some_and(|psi_edge| {
                            edge.work.iter().all(|w| {
                                w.units != 0
                                    && w.site
                                        == operation_evidence::provenance::PsiProvenance::Edge(
                                            psi_edge,
                                        )
                            })
                        })
                };
            if !edge_work_claims_own_edge(taken)
                || full_then[..full_then.len() - 1].iter().any(|&idx| {
                    matches!(
                        &function.blocks[idx].terminator,
                        SelectedTerminator::Jump { successor, .. }
                            if !edge_work_claims_own_edge(successor)
                    )
                })
            {
                continue;
            }
            if zero_cmp_vreg.is_some()
                && ret_t_ref
                    .implicit_uses
                    .iter()
                    .any(|unit| nzcv_units.contains(unit))
            {
                continue;
            }

            let trailing_flag_group_start = if zero_cmp_vreg.is_some() {
                None
            } else {
                find_trailing_flag_group_start(
                    &function.blocks[header_idx].instructions,
                    nzcv_units,
                    full_then
                        .iter()
                        .chain(full_else.iter())
                        .flat_map(|&idx| function.blocks[idx].instructions.iter()),
                )
            };
            if let Some(start) = trailing_flag_group_start
                && !function.boundary_settlements.is_empty()
                && function.boundary_settlements.iter().any(|s| {
                    s.block == function.blocks[header_idx].id
                        && (s.instruction_index as usize) >= start
                })
            {
                continue;
            }
            let can_clobber_flags = zero_cmp_vreg.is_some() || trailing_flag_group_start.is_some();
            let clobberable_flag_units = can_clobber_flags.then_some(nzcv_units);

            let insertion_limit =
                trailing_flag_group_start.unwrap_or(function.blocks[header_idx].instructions.len());
            let speculation_site = literal_policy
                .as_ref()
                .map(|policy| LiteralSpeculationSite {
                    policy,
                    function: &*function,
                    header: header_idx,
                    insertion_limit,
                });
            if let Some(site) = &speculation_site {
                site.policy.begin_diamond();
            }
            let arm_chain_safe = |arm_blocks: &[usize]| -> bool {
                let mut local_flags = false;
                arm_blocks.iter().all(|&idx| {
                    arm_instructions_are_safe_with_limits(
                        &function.blocks[idx].instructions,
                        mem_access_insts,
                        vreg_info,
                        gpr64_class,
                        clobberable_flag_units,
                        MAX_RETURN_PER_ARM_INSTS,
                        MAX_RETURN_PER_ARM_NON_COPY,
                        &mut local_flags,
                        speculation_site.as_ref(),
                    )
                })
            };
            if !arm_chain_safe(&full_then) || !arm_chain_safe(&full_else) {
                continue;
            }

            // Require single-def SSA inside return arms so no live multi-def
            // register or VirtualRegisterOrigin can be disturbed.
            let any_mdef = full_then
                .iter()
                .chain(full_else.iter())
                .any(|&idx| arm_has_mdef(&function.blocks[idx].instructions, multi_def_vregs));
            if any_mdef {
                continue;
            }

            let mut ret_inst = ret_t_ref.clone();
            let ret_edge = *ret_t_edge;
            let mut ret_e_prov = ret_e_ref.provenance.clone();
            // Keep only the `then` path's work settlements (verified equal to `else`)
            // so total settled work is never doubled.
            ret_e_prov.clear_work();
            let mut merged_prov = branch_inst.provenance.clone();
            let select_provenance = inlined_context_provenance(&branch_inst.provenance);
            for &idx in &full_then[..full_then.len() - 1] {
                if let SelectedTerminator::Jump {
                    instruction,
                    successor,
                } = &function.blocks[idx].terminator
                {
                    merge_provenance_data(&mut merged_prov, instruction.provenance.clone());
                    if !successor.work.is_empty() {
                        let data = &mut *merged_prov;
                        if let Some(edge) = successor.psi_edge
                            && !data.edges.contains(&edge)
                        {
                            data.edges.push(edge);
                        }
                        for w in &successor.work {
                            if let Some(existing) = data
                                .work
                                .iter_mut()
                                .find(|existing| existing.site == w.site)
                            {
                                existing.units = existing.units.saturating_add(w.units);
                            } else {
                                data.work.push(*w);
                            }
                        }
                        if data.edges.len() > 1 {
                            if !data.edges.is_sorted() {
                                data.edges.sort();
                            }
                            data.edges.dedup();
                        }
                    }
                }
            }
            if !taken.work.is_empty() {
                let data = &mut *merged_prov;
                if let Some(edge) = taken.psi_edge
                    && !data.edges.contains(&edge)
                {
                    data.edges.push(edge);
                }
                for w in &taken.work {
                    if let Some(existing) = data
                        .work
                        .iter_mut()
                        .find(|existing| existing.site == w.site)
                    {
                        existing.units = existing.units.saturating_add(w.units);
                    } else {
                        data.work.push(*w);
                    }
                }
                if data.edges.len() > 1 {
                    if !data.edges.is_sorted() {
                        data.edges.sort();
                    }
                    data.edges.dedup();
                }
            }
            for &idx in &full_else[..full_else.len() - 1] {
                if let SelectedTerminator::Jump { instruction, .. } =
                    &function.blocks[idx].terminator
                {
                    let mut else_prov = instruction.provenance.clone();
                    else_prov.clear_work();
                    merge_provenance_data(&mut merged_prov, else_prov);
                }
            }
            merge_provenance_data(&mut merged_prov, ret_e_prov);
            merge_provenance_data(&mut ret_inst.provenance, merged_prov);
            if !ret_inst.provenance.work_settles_only_claimed_sites() {
                continue;
            }

            let true_path = taken.block;
            let false_path = fallthrough.block;
            let mut moved_then = Vec::with_capacity(then_inst_total);
            for &idx in &full_then {
                moved_then.extend(std::mem::take(&mut function.blocks[idx].instructions));
            }
            let mut moved_else = Vec::with_capacity(else_inst_total);
            for &idx in &full_else {
                moved_else.extend(std::mem::take(&mut function.blocks[idx].instructions));
            }

            let mut select_insts = Vec::new();
            if let Some((true_arg, false_arg, scalar_type)) = ret_val_pair {
                // The opposite result may replace the whole select if it also
                // agrees here. Otherwise simplify each input under its own guard.
                let mut selected_true = true_arg;
                let mut selected_false = false_arg;
                let mut common = (true_arg == false_arg).then_some(true_arg);
                if let Some(ranges) = ranges.filter(|ranges| {
                    !changed && common.is_none() && !ranges.block_entries.is_empty()
                }) {
                    for (path, arm, selected, other_arm, other) in [
                        (
                            true_path,
                            &moved_then,
                            &mut selected_true,
                            &moved_else,
                            false_arg,
                        ),
                        (
                            false_path,
                            &moved_else,
                            &mut selected_false,
                            &moved_then,
                            true_arg,
                        ),
                    ] {
                        let source = return_source_on_path(arm, *selected, path, ranges);
                        if source == return_source_on_path(other_arm, other, path, ranges) {
                            common = Some(other);
                            break;
                        }
                        if vreg_info.get(&source) == Some(&(gpr64_class, scalar_type))
                            && !multi_def_vregs.contains(&source)
                        {
                            *selected = source;
                        }
                    }
                }
                if let Some(source) = common {
                    ret_inst.operands[0].virtual_register = source;
                } else {
                    let sel_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    let sel_vreg = VirtualRegisterId(next_vreg_id);
                    next_vreg_id += 1;
                    function.virtual_registers.push(VirtualRegister {
                        id: sel_vreg,
                        scalar_type,
                        class: gpr64_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: sel_inst_id,
                            operand: 2,
                        },
                        entry_fixed_view: None,
                        definition_site: None,
                    });
                    select_insts.push(SelectedInstruction {
                        id: sel_inst_id,
                        kind: SelectedInstructionKind::SelectI64 { condition: cond },
                        constraint: select_key,
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: selected_true,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: selected_false,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 2,
                                virtual_register: sel_vreg,
                                access: RegisterOperandAccess::Def,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: (nzcv_units.to_vec()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: select_provenance.clone(),
                    });
                    ret_inst.operands[0].virtual_register = sel_vreg;
                }
            }

            let header = &mut function.blocks[header_idx];
            if let Some(cond_vreg) = zero_cmp_vreg {
                header.instructions.extend(moved_then);
                header.instructions.extend(moved_else);
                if !select_insts.is_empty() {
                    let cmp0 = cmp0_row.expect("checked above");
                    let cmp_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    header.instructions.push(SelectedInstruction {
                        id: cmp_inst_id,
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: cond_vreg,
                            access: RegisterOperandAccess::Use,
                            class: gpr64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (cmp0.implicit_uses.as_slice()).into(),
                        implicit_defs: (cmp0.implicit_defs.as_slice()).into(),
                        clobbers: (cmp0.clobbers.as_slice()).into(),
                        provenance: select_provenance.clone(),
                    });
                }
                header.instructions.extend(select_insts);
            } else {
                let trailing_flag_group = trailing_flag_group_start
                    .map(|start| header.instructions.split_off(start))
                    .unwrap_or_default();
                header.instructions.extend(moved_then);
                header.instructions.extend(moved_else);
                // A lone pure comparison has no remaining consumer when
                // this return needs no select. Preserve its work on return.
                if select_insts.is_empty()
                    && let [compare] = trailing_flag_group.as_slice()
                    && ret_inst.implicit_uses.iter().all(|unit| {
                        !compare.implicit_defs.contains(unit) && !compare.clobbers.contains(unit)
                    })
                    && compare.implicit_uses.is_empty()
                    && compare.provenance.edges.is_empty()
                    && !compare.provenance.has_any_obligations()
                    && compare.provenance.work_settles_only_claimed_sites()
                    && !origin_vregs_by_inst.contains_key(&compare.id)
                    && !mem_access_insts.contains(&compare.id)
                {
                    merge_provenance_data(&mut ret_inst.provenance, compare.provenance.clone());
                } else {
                    header.instructions.extend(trailing_flag_group);
                }
                header.instructions.extend(select_insts);
            }

            header.terminator = SelectedTerminator::Return {
                instruction: ret_inst,
                psi_return_edge: ret_edge,
            };
            for &idx in full_then.iter().chain(full_else.iter()) {
                removed[idx] = true;
                touched[idx] = true;
            }
            touched[header_idx] = true;
            changed = true;
            continue;
        }
        if join_idx == header_idx
            || removed[join_idx]
            || touched[join_idx]
            || join_idx == entry_idx
            || then_blocks.contains(&join_idx)
            || else_blocks.contains(&join_idx)
            || then_blocks.iter().any(|b| else_blocks.contains(b))
        {
            continue;
        }

        let join_id = function.blocks[join_idx].id;
        let join_psi_edge = then_join_succ
            .psi_edge
            .or(else_join_succ.psi_edge)
            .or(taken.psi_edge)
            .or(fallthrough.psi_edge);
        let join_edge_plan = match function.blocks[join_idx].origin {
            SelectedBlockOrigin::Source(_) if join_psi_edge.is_some() => {
                Some((SelectedSuccessorRole::Semantic, join_psi_edge))
            }
            SelectedBlockOrigin::EdgeTransfer {
                edge: owner,
                target,
            } if join_psi_edge == Some(owner)
                && target == then_join_succ.source_target
                && then_join_succ
                    .bindings
                    .iter()
                    .all(|b| b.transport == SelectedValueTransport::Unused)
                && else_join_succ
                    .bindings
                    .iter()
                    .all(|b| b.transport == SelectedValueTransport::Unused) =>
            {
                Some((SelectedSuccessorRole::Semantic, Some(owner)))
            }
            SelectedBlockOrigin::Operation { source, operation }
                if matches!(
                    function.blocks[header_idx].origin,
                    SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. }
                ) && source == function.blocks[header_idx].source_block()
                    && source == then_join_succ.source_target
                    && then_join_succ.bindings.is_empty()
                    && else_join_succ.bindings.is_empty()
                    && then_join_succ.structural_bindings.is_empty()
                    && branch_inst.provenance.edges.is_empty()
                    && branch_inst.provenance.work.is_empty()
                    && then_blocks.iter().chain(else_blocks.iter()).all(|&idx| {
                        let term = terminator_instruction(&function.blocks[idx].terminator);
                        term.provenance.edges.is_empty()
                            && term.provenance.work.is_empty()
                            && function.blocks[idx].instructions.iter().all(|inst| {
                                !matches!(inst.kind, SelectedInstructionKind::CopyI64)
                                    || (inst.provenance.edges.is_empty()
                                        && inst.provenance.work.is_empty())
                            })
                    })
                    && (branch_inst.provenance.operations.contains(&operation)
                        || then_blocks.iter().chain(else_blocks.iter()).any(|&idx| {
                            terminator_instruction(&function.blocks[idx].terminator)
                                .provenance
                                .operations
                                .contains(&operation)
                        })) =>
            {
                Some((
                    SelectedSuccessorRole::OperationContinuation { operation },
                    None,
                ))
            }
            SelectedBlockOrigin::Source(_)
            | SelectedBlockOrigin::Operation { .. }
            | SelectedBlockOrigin::CaseDispatch { .. }
            | SelectedBlockOrigin::EdgeTransfer { .. } => None,
        };
        let Some((join_role, join_psi_edge)) = join_edge_plan else {
            continue;
        };

        let join_reads_flags = flags_live_on_entry.get(join_idx).copied().unwrap_or(true);
        if join_reads_flags && zero_cmp_vreg.is_some() {
            continue;
        }

        let trailing_flag_group_start = if zero_cmp_vreg.is_some() {
            None
        } else {
            find_trailing_flag_group_start(
                &function.blocks[header_idx].instructions,
                nzcv_units,
                then_blocks
                    .iter()
                    .chain(else_blocks.iter())
                    .flat_map(|&idx| function.blocks[idx].instructions.iter()),
            )
        };
        let can_clobber_flags = zero_cmp_vreg.is_some() || trailing_flag_group_start.is_some();
        let clobberable_flag_units = can_clobber_flags.then_some(nzcv_units);

        // Check if both arms end with an identical-slot local frame store
        // (`Store64` / `Store32Frame` / `Store16Frame` / `Store8Frame`) that
        // can be sunk past the join via `SelectI64` / `MaterializeBoolean*`.
        let sunk_store_info: Option<(LocalStorageSlotId, u32, u8, ScalarType)> = (|| {
            let &then_last = then_blocks.last()?;
            let &else_last = else_blocks.last()?;
            let st_t = function.blocks[then_last].instructions.last()?;
            let st_e = function.blocks[else_last].instructions.last()?;
            let (slot_t, off_t, width_t) = local_frame_store_target(st_t.kind)?;
            let (slot_e, off_e, width_e) = local_frame_store_target(st_e.kind)?;
            let scratch_ok = match (st_t.operands.len(), st_e.operands.len()) {
                (1, 1) => !origin_vregs_by_inst.contains_key(&st_e.id),
                (2, 2) => {
                    let s_t = &st_t.operands[1];
                    let s_e = &st_e.operands[1];
                    s_t.access == RegisterOperandAccess::Def
                        && s_e.access == RegisterOperandAccess::Def
                        && s_t.fixed_view.is_none()
                        && s_e.fixed_view.is_none()
                        && s_t.tied_to.is_none()
                        && s_e.tied_to.is_none()
                        && s_t.early_clobber == s_e.early_clobber
                        && use_counts.get(s_t.virtual_register.0).copied().unwrap_or(0) == 0
                        && use_counts.get(s_e.virtual_register.0).copied().unwrap_or(0) == 0
                        && origin_vregs_by_inst
                            .get(&st_e.id)
                            .is_none_or(|regs| !regs.has_other_than(s_e.virtual_register))
                }
                _ => false,
            };
            if slot_t != slot_e
                || off_t != off_e
                || width_t != width_e
                || st_t.constraint != st_e.constraint
                || !scratch_ok
                || st_t.operands[0].access != RegisterOperandAccess::Use
                || st_e.operands[0].access != RegisterOperandAccess::Use
                || st_t.operands[0].fixed_view.is_some()
                || st_e.operands[0].fixed_view.is_some()
                || st_t.operands[0].tied_to.is_some()
                || st_e.operands[0].tied_to.is_some()
                || st_t.operands[0].early_clobber
                || st_e.operands[0].early_clobber
                || st_t.clobbers != st_e.clobbers
                || (join_reads_flags && !st_t.clobbers.is_empty())
                || st_t.clobbers.iter().any(|u| !nzcv_units.contains(u))
                || st_t.implicit_uses != st_e.implicit_uses
                || st_t.implicit_uses.iter().any(|u| nzcv_units.contains(u))
                || !st_t.implicit_defs.is_empty()
                || !st_e.implicit_defs.is_empty()
                || st_t.provenance.has_any_obligations()
                || st_e.provenance.has_any_obligations()
                || obligation_mem_insts.contains(&st_t.id)
                || obligation_mem_insts.contains(&st_e.id)
                || !st_t.provenance.work.is_empty()
                || !st_e.provenance.work.is_empty()
            {
                return None;
            }
            let &(c_t, ty_t) = vreg_info.get(&st_t.operands[0].virtual_register)?;
            let &(c_e, ty_e) = vreg_info.get(&st_e.operands[0].virtual_register)?;
            if c_t != gpr64_class || c_e != gpr64_class || ty_t != ty_e {
                return None;
            }
            Some((slot_t, off_t, width_t, ty_t))
        })();
        let has_sunk_store = sunk_store_info.is_some();
        let then_last_blk = then_blocks.last().copied();
        let else_last_blk = else_blocks.last().copied();
        let arm_slice = |idx: usize| -> &[SelectedInstruction] {
            let insts = &function.blocks[idx].instructions;
            if has_sunk_store && (Some(idx) == then_last_blk || Some(idx) == else_last_blk) {
                &insts[..insts.len() - 1]
            } else {
                insts.as_slice()
            }
        };

        let then_nc: usize = then_blocks
            .iter()
            .map(|&idx| count_effective_non_copy(arm_slice(idx)).0)
            .sum();
        let else_nc: usize = else_blocks
            .iter()
            .map(|&idx| count_effective_non_copy(arm_slice(idx)).0)
            .sum();
        let total_non_copy = then_nc + else_nc;
        let is_select_chain_diamond = then_nc.min(else_nc) <= 2
            && total_non_copy <= MAX_RETURN_TOTAL_NON_COPY
            && then_blocks
                .iter()
                .chain(else_blocks.iter())
                .all(|&idx| arm_slice(idx).iter().all(is_pure_select_chain_inst));
        let (arm_max_insts, arm_max_nc, total_max_nc) = if is_select_chain_diamond {
            (
                MAX_RETURN_PER_ARM_INSTS,
                MAX_RETURN_PER_ARM_NON_COPY,
                MAX_RETURN_TOTAL_NON_COPY,
            )
        } else {
            (MAX_PER_ARM_INSTS, MAX_PER_ARM_NON_COPY, MAX_TOTAL_NON_COPY)
        };
        let has_settlement_in_arms = !function.boundary_settlements.is_empty()
            && function.boundary_settlements.iter().any(|s| {
                (trailing_flag_group_start.is_some_and(|start| {
                    s.block == function.blocks[header_idx].id
                        && (s.instruction_index as usize) >= start
                })) || then_blocks
                    .iter()
                    .chain(else_blocks.iter())
                    .any(|&idx| function.blocks[idx].id == s.block)
            });
        let insertion_limit =
            trailing_flag_group_start.unwrap_or(function.blocks[header_idx].instructions.len());
        let speculation_site = literal_policy
            .as_ref()
            .map(|policy| LiteralSpeculationSite {
                policy,
                function: &*function,
                header: header_idx,
                insertion_limit,
            });
        if let Some(site) = &speculation_site {
            site.policy.begin_diamond();
        }
        if has_settlement_in_arms
            || total_non_copy > total_max_nc
            || !then_blocks.iter().chain(else_blocks.iter()).all(|&idx| {
                arm_instructions_are_safe(
                    arm_slice(idx),
                    mem_access_insts,
                    vreg_info,
                    gpr64_class,
                    clobberable_flag_units,
                    arm_max_insts,
                    arm_max_nc,
                    speculation_site.as_ref(),
                )
            })
        {
            continue;
        }

        // Check shared multi-def destinations across the two arms.
        let mut then_mdefs = SmallVregSet::new();
        for &idx in &then_blocks {
            collect_arm_mdefs_into(arm_slice(idx), multi_def_vregs, &mut then_mdefs);
        }
        let mut else_mdefs = SmallVregSet::new();
        for &idx in &else_blocks {
            collect_arm_mdefs_into(arm_slice(idx), multi_def_vregs, &mut else_mdefs);
        }
        let mut shared_mdefs = SmallVregSet::new();
        shared_mdefs.extend(then_mdefs.iter().copied());
        shared_mdefs.extend(else_mdefs.iter().copied());
        if then_mdefs.has_symmetric_difference(&else_mdefs) {
            // Any multi-def written by only one arm must already be live before
            // the branch at `header_idx` so its pre-branch value is guaranteed
            // defined for the other path.
            let header_id = function.blocks[header_idx].id;
            live_before_branch.clear();
            for r in &function.virtual_registers {
                if matches!(r.origin, VirtualRegisterOrigin::EntryParameter { .. })
                    || matches!(
                        r.origin,
                        VirtualRegisterOrigin::BlockParameter { block, .. }
                            if block == header_id || block == function.entry_block
                    )
                {
                    live_before_branch.insert(r.id);
                }
            }
            let header_prefix_len =
                trailing_flag_group_start.unwrap_or(function.blocks[header_idx].instructions.len());
            for inst in &function.blocks[header_idx].instructions[..header_prefix_len] {
                for op in &inst.operands {
                    if op.access == RegisterOperandAccess::Def {
                        live_before_branch.insert(op.virtual_register);
                    }
                }
            }
            if entry_idx != header_idx {
                for inst in &function.blocks[entry_idx].instructions {
                    for op in &inst.operands {
                        if op.access == RegisterOperandAccess::Def {
                            live_before_branch.insert(op.virtual_register);
                        }
                    }
                }
            }
            if !then_mdefs
                .all_symmetric_difference(&else_mdefs, |v| live_before_branch.contains(&v))
            {
                continue;
            }
        }

        if then_join_succ.bindings.len() != else_join_succ.bindings.len() {
            continue;
        }

        let mut binding_selects: Vec<(
            usize,
            VirtualRegisterId,
            VirtualRegisterId,
            VirtualRegisterId,
            ScalarType,
        )> = Vec::new();
        let mut bindings_ok = true;
        for (bi, (tb, eb)) in then_join_succ
            .bindings
            .iter()
            .zip(else_join_succ.bindings.iter())
            .enumerate()
        {
            if tb.semantic.parameter != eb.semantic.parameter {
                bindings_ok = false;
                break;
            }
            match (tb.transport, eb.transport) {
                (SelectedValueTransport::Unused, SelectedValueTransport::Unused) => {}
                (
                    SelectedValueTransport::Registers {
                        argument: a_t,
                        parameter: p_t,
                    },
                    SelectedValueTransport::Registers {
                        argument: a_e,
                        parameter: p_e,
                    },
                ) if p_t == p_e => {
                    if a_t != a_e {
                        let Some(&(p_class, p_ty)) = vreg_info.get(&p_t) else {
                            bindings_ok = false;
                            break;
                        };
                        let t_ok = vreg_info.get(&a_t).is_some_and(|&(c, _)| c == gpr64_class);
                        let e_ok = vreg_info.get(&a_e).is_some_and(|&(c, _)| c == gpr64_class);
                        if p_class != gpr64_class || !t_ok || !e_ok {
                            bindings_ok = false;
                            break;
                        }
                        binding_selects.push((bi, p_t, a_t, a_e, p_ty));
                    }
                }
                _ => {
                    bindings_ok = false;
                    break;
                }
            }
        }
        // Cleanup can leave two direct edges with distinct join arguments.
        // No arm instructions need moving in that case.
        if !bindings_ok
            || (then_blocks.is_empty() && else_blocks.is_empty() && binding_selects.is_empty())
            || binding_selects.len() + shared_mdefs.len() + usize::from(has_sunk_store)
                > MAX_SELECTS_PER_DIAMOND
        {
            continue;
        }

        // Preserve logical work settlements soundly: both paths must settle the
        // exact same control-flow edge work units. When an earlier cleanup pass
        // folded an in-block operation onto one arm's `Jump` terminator while
        // the other arm's `Jump` carries no work, re-home that arm's `Operation`
        // work onto a surviving pure arm instruction (which executes
        // unconditionally in `header`) so the replacement `Jump` to `Join`
        // neither drops nor doubles work.
        let path_work_summary = |branch_edge: &selected_instructions::SelectedSuccessor,
                                 arm_blocks: &[usize]|
         -> (u64, u64, bool, bool) {
            let mut edge_units = work_units(&branch_edge.work);
            let mut jinst_units = 0u64;
            let mut has_edge_work = !branch_edge.work.is_empty();
            let mut jinst_ops_only = true;
            for &idx in arm_blocks {
                if let SelectedTerminator::Jump {
                    instruction,
                    successor,
                } = &function.blocks[idx].terminator
                {
                    edge_units += work_units(&successor.work);
                    jinst_units += work_units(&instruction.provenance.work);
                    has_edge_work |= !successor.work.is_empty();
                    if !instruction.provenance.work.is_empty()
                        && (!instruction.provenance.work_settles_only_claimed_sites()
                            || !instruction.provenance.work.iter().all(|settlement| {
                                matches!(
                                    settlement.site,
                                    operation_evidence::provenance::PsiProvenance::Operation(_)
                                )
                            }))
                    {
                        jinst_ops_only = false;
                    }
                }
            }
            (edge_units, jinst_units, has_edge_work, jinst_ops_only)
        };
        let (then_edge_units, then_jinst_units, then_has_work, then_jinst_ops_only) =
            path_work_summary(taken, &then_blocks);
        let (else_edge_units, else_jinst_units, _, else_jinst_ops_only) =
            path_work_summary(fallthrough, &else_blocks);
        let then_work_units = then_edge_units + then_jinst_units;
        let else_work_units = else_edge_units + else_jinst_units;
        let sunk_count = usize::from(has_sunk_store);
        let rehome_jump_work_to_arm: Option<bool> = if then_work_units == else_work_units {
            None
        } else if then_edge_units == else_edge_units
            && then_jinst_units == 0
            && else_jinst_units > 0
            && else_jinst_ops_only
            && else_blocks
                .iter()
                .map(|&idx| function.blocks[idx].instructions.len())
                .sum::<usize>()
                > sunk_count
        {
            Some(false)
        } else if then_edge_units == else_edge_units
            && else_jinst_units == 0
            && then_jinst_units > 0
            && then_jinst_ops_only
            && then_blocks
                .iter()
                .map(|&idx| function.blocks[idx].instructions.len())
                .sum::<usize>()
                > sunk_count
        {
            Some(true)
        } else {
            continue;
        };
        if matches!(
            join_role,
            SelectedSuccessorRole::OperationContinuation { .. }
        ) && then_has_work
        {
            continue;
        }

        let rehomed_arm_prov: Option<SelectedInstructionProvenance> = if let Some(is_then_arm) =
            rehome_jump_work_to_arm
        {
            let arm_blocks = if is_then_arm {
                &then_blocks
            } else {
                &else_blocks
            };
            let Some(first_inst) = arm_blocks
                .iter()
                .find_map(|&idx| function.blocks[idx].instructions.first())
            else {
                continue;
            };
            let mut host_prov = first_inst.provenance.clone();
            for &idx in arm_blocks {
                let SelectedTerminator::Jump { instruction, .. } = &function.blocks[idx].terminator
                else {
                    unreachable!()
                };
                if !instruction.provenance.work.is_empty() {
                    merge_provenance_data(&mut host_prov, instruction.provenance.clone());
                }
            }
            if !host_prov.work_settles_only_claimed_sites() {
                continue;
            }
            Some(host_prov)
        } else {
            None
        };

        let branch_id = branch_inst.id;
        let mut merged_prov = branch_inst.provenance.clone();
        let select_provenance = inlined_context_provenance(&branch_inst.provenance);
        for &idx in &then_blocks {
            let SelectedTerminator::Jump { instruction, .. } = &function.blocks[idx].terminator
            else {
                unreachable!()
            };
            let mut then_prov = instruction.provenance.clone();
            if rehome_jump_work_to_arm == Some(true) {
                then_prov.clear_work();
            }
            merge_provenance_data(&mut merged_prov, then_prov);
        }
        for &idx in &else_blocks {
            let SelectedTerminator::Jump { instruction, .. } = &function.blocks[idx].terminator
            else {
                unreachable!()
            };
            let mut else_prov = instruction.provenance.clone();
            else_prov.clear_work();
            merge_provenance_data(&mut merged_prov, else_prov);
        }
        if !merged_prov.work_settles_only_claimed_sites() {
            continue;
        }

        // All checks passed! Perform the rewrite.
        let then_path_work = if then_has_work {
            let mut work = taken.work.clone();
            for &idx in &then_blocks {
                if let SelectedTerminator::Jump { successor, .. } = &function.blocks[idx].terminator
                {
                    work.extend(successor.work.iter().cloned());
                }
            }
            work
        } else {
            Vec::new()
        };
        // The header had a `ConditionalBranch`, so its origin is `Source`, `CaseDispatch`, or
        // `Operation` (never `EdgeTransfer`). `join_role` is `Semantic` for `Source`/`EdgeTransfer`
        // joins and `OperationContinuation { operation }` for `Operation` joins, matching
        // `liveness::edge_values::validate_transports`.
        let mut new_bindings = then_join_succ.bindings.clone();
        let join_source_target = then_join_succ.source_target;
        let join_structural_bindings = then_join_succ.structural_bindings.clone();

        let mut raw_then = Vec::new();
        for &idx in &then_blocks {
            raw_then.extend(std::mem::take(&mut function.blocks[idx].instructions));
        }
        let mut raw_else = Vec::new();
        for &idx in &else_blocks {
            raw_else.extend(std::mem::take(&mut function.blocks[idx].instructions));
        }
        if let Some(host_prov) = rehomed_arm_prov {
            if rehome_jump_work_to_arm == Some(true) {
                raw_then[0].provenance = host_prov;
            } else {
                raw_else[0].provenance = host_prov;
            }
        }
        let sunk_stores = if has_sunk_store {
            Some((
                raw_then.pop().expect("checked non-empty then local store"),
                raw_else.pop().expect("checked non-empty else local store"),
            ))
        } else {
            None
        };

        let mut new_vregs = Vec::new();
        let mut elided_inst_ids: Vec<SelectedInstructionId> = Vec::new();
        let (mut moved_then, then_remap) = lower_arm_shared_defs(
            raw_then,
            &shared_mdefs,
            vreg_info,
            origin_vregs_by_inst,
            gpr64_class,
            &mut next_vreg_id,
            &mut new_vregs,
            &mut elided_inst_ids,
            &mut merged_prov,
        );
        let (mut moved_else, else_remap) = lower_arm_shared_defs(
            raw_else,
            &shared_mdefs,
            vreg_info,
            origin_vregs_by_inst,
            gpr64_class,
            &mut next_vreg_id,
            &mut new_vregs,
            &mut elided_inst_ids,
            &mut merged_prov,
        );

        let mut select_insts = Vec::with_capacity(binding_selects.len() + shared_mdefs.len());
        let mut rehomed_origins: Vec<(VirtualRegisterId, SelectedInstructionId, u16)> = Vec::new();

        // 1. Emit `SelectI64` for shared multi-def destinations (writing directly to `dst`).
        for &dst in &shared_mdefs {
            let true_arg = then_remap.get(dst).unwrap_or(dst);
            let false_arg = else_remap.get(dst).unwrap_or(dst);
            if true_arg == false_arg {
                // Both arms produce the identical value; if it's already in `dst`, nothing to do.
                if true_arg != dst {
                    let sel_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    rehomed_origins.push((dst, sel_inst_id, 1));
                    select_insts.push(SelectedInstruction {
                        id: sel_inst_id,
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: keys.copy_i64,
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: true_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: dst,
                                access: RegisterOperandAccess::Def,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: select_provenance.clone(),
                    });
                }
                continue;
            }
            let sel_inst_id = SelectedInstructionId(next_inst_id);
            next_inst_id += 1;
            rehomed_origins.push((dst, sel_inst_id, 2));
            select_insts.push(SelectedInstruction {
                id: sel_inst_id,
                kind: SelectedInstructionKind::SelectI64 { condition: cond },
                constraint: select_key,
                operands: (vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: true_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: false_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 2,
                        virtual_register: dst,
                        access: RegisterOperandAccess::Def,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ])
                .into(),
                implicit_uses: (nzcv_units.to_vec()).into(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: select_provenance.clone(),
            });
        }

        // 2. Emit `SelectI64` for join-edge `BlockParameter` bindings.
        for (bi, param, raw_true_arg, raw_false_arg, scalar_type) in binding_selects {
            let true_arg = then_remap.get(raw_true_arg).unwrap_or(raw_true_arg);
            let false_arg = else_remap.get(raw_false_arg).unwrap_or(raw_false_arg);
            if true_arg == false_arg {
                let existing_sv = function
                    .virtual_registers
                    .iter()
                    .chain(new_vregs.iter())
                    .find(|r| r.id == true_arg && r.scalar_type == scalar_type)
                    .and_then(|r| match r.origin {
                        VirtualRegisterOrigin::EntryParameter { source_value, .. }
                        | VirtualRegisterOrigin::BlockParameter { source_value, .. }
                        | VirtualRegisterOrigin::InstructionResult { source_value, .. } => {
                            Some(source_value)
                        }
                        VirtualRegisterOrigin::ActivationOwner
                        | VirtualRegisterOrigin::StructuralParameter { .. }
                        | VirtualRegisterOrigin::InstructionScratch { .. }
                        | VirtualRegisterOrigin::StructuralObservation { .. }
                        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                        | VirtualRegisterOrigin::SpillAddress { .. }
                        | VirtualRegisterOrigin::AbiTransport { .. } => None,
                    });
                if let Some(sv) = existing_sv {
                    new_bindings[bi].semantic.argument = sv;
                    new_bindings[bi].transport = SelectedValueTransport::Registers {
                        argument: true_arg,
                        parameter: param,
                    };
                } else {
                    let copy_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    let sel_vreg = VirtualRegisterId(next_vreg_id);
                    next_vreg_id += 1;
                    let sv = new_bindings[bi].semantic.parameter;
                    new_vregs.push(VirtualRegister {
                        id: sel_vreg,
                        scalar_type,
                        class: gpr64_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: copy_inst_id,
                            source_value: sv,
                        },
                        entry_fixed_view: None,
                        definition_site: None,
                    });
                    select_insts.push(SelectedInstruction {
                        id: copy_inst_id,
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: keys.copy_i64,
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: true_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: sel_vreg,
                                access: RegisterOperandAccess::Def,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: select_provenance.clone(),
                    });
                    new_bindings[bi].semantic.argument = sv;
                    new_bindings[bi].transport = SelectedValueTransport::Registers {
                        argument: sel_vreg,
                        parameter: param,
                    };
                }
                continue;
            }
            let sel_inst_id = SelectedInstructionId(next_inst_id);
            next_inst_id += 1;
            let sel_vreg = VirtualRegisterId(next_vreg_id);
            next_vreg_id += 1;
            let sv = new_bindings[bi].semantic.parameter;
            new_vregs.push(VirtualRegister {
                id: sel_vreg,
                scalar_type,
                class: gpr64_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: sel_inst_id,
                    source_value: sv,
                },
                entry_fixed_view: None,
                definition_site: None,
            });
            select_insts.push(SelectedInstruction {
                id: sel_inst_id,
                kind: SelectedInstructionKind::SelectI64 { condition: cond },
                constraint: select_key,
                operands: (vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: true_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: false_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 2,
                        virtual_register: sel_vreg,
                        access: RegisterOperandAccess::Def,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ])
                .into(),
                implicit_uses: (nzcv_units.to_vec()).into(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: select_provenance.clone(),
            });
            new_bindings[bi].semantic.argument = sv;
            new_bindings[bi].transport = SelectedValueTransport::Registers {
                argument: sel_vreg,
                parameter: param,
            };
        }

        // 3. Emit `MaterializeBoolean*` / `SelectI64` + single sunk local frame store.
        let mut sunk_store_forward: Option<(
            LocalStorageSlotId,
            u32,
            u8,
            ScalarType,
            VirtualRegisterId,
            bool,
        )> = None;
        if let (
            Some((mut then_store, else_store)),
            Some((sunk_slot, sunk_off, sunk_width, scalar_type)),
        ) = (sunk_stores, sunk_store_info)
        {
            let raw_t = then_store.operands[0].virtual_register;
            let raw_e = else_store.operands[0].virtual_register;
            let true_arg = then_remap.get(raw_t).unwrap_or(raw_t);
            let false_arg = else_remap.get(raw_e).unwrap_or(raw_e);
            let const_slices = [
                moved_then.as_slice(),
                moved_else.as_slice(),
                function.blocks[header_idx].instructions.as_slice(),
            ];
            let t_const = (!multi_def_vregs.contains(&true_arg))
                .then(|| lookup_const_01(true_arg, &const_slices))
                .flatten();
            let f_const = (!multi_def_vregs.contains(&false_arg))
                .then(|| lookup_const_01(false_arg, &const_slices))
                .flatten();
            let (stored_vreg, stored_is_bool_01) = if true_arg == false_arg {
                (true_arg, matches!(t_const, Some(0 | 1)))
            } else {
                let is_bool_01 =
                    matches!((t_const, f_const), (Some(1), Some(0)) | (Some(0), Some(1)));
                let sel_inst_id = SelectedInstructionId(next_inst_id);
                next_inst_id += 1;
                let sel_vreg = VirtualRegisterId(next_vreg_id);
                next_vreg_id += 1;
                if mat_bool_supported
                    && let Some(mat_kind) = materialize_boolean_for_select(cond, t_const, f_const)
                {
                    let mut prune_dead_const =
                        |arm_insts: &mut Vec<SelectedInstruction>,
                         raw_vreg: VirtualRegisterId,
                         remapped_vreg: VirtualRegisterId| {
                            if raw_vreg != remapped_vreg
                                || multi_def_vregs.contains(&remapped_vreg)
                                || shared_mdefs.contains(&remapped_vreg)
                                || use_counts.get(remapped_vreg.0).copied().unwrap_or(0) != 1
                                || new_bindings.iter().any(|b| {
                                    matches!(
                                        b.transport,
                                        SelectedValueTransport::Registers { argument, .. }
                                            if argument == remapped_vreg
                                    )
                                })
                            {
                                return;
                            }
                            if let Some(pos) = arm_insts.iter().position(|inst| {
                                matches!(inst.kind, SelectedInstructionKind::MaterializeI64 { .. })
                                    && inst.operands.len() == 1
                                    && inst.operands[0].access == RegisterOperandAccess::Def
                                    && inst.operands[0].virtual_register == remapped_vreg
                                    && inst.operands[0].fixed_view.is_none()
                                    && inst.operands[0].tied_to.is_none()
                                    && inst.implicit_uses.is_empty()
                                    && inst.implicit_defs.is_empty()
                                    && inst.clobbers.is_empty()
                                    && !inst.provenance.has_any_obligations()
                                    && inst.provenance.edges.is_empty()
                                    && inst.provenance.work_settles_only_claimed_sites()
                                    && !origin_vregs_by_inst
                                        .get(&inst.id)
                                        .is_some_and(|regs| regs.has_other_than(remapped_vreg))
                            }) {
                                let dead = arm_insts.remove(pos);
                                merge_provenance_data(&mut merged_prov, dead.provenance);
                                removed_scratch_vregs.push(remapped_vreg);
                            }
                        };
                    prune_dead_const(&mut moved_then, raw_t, true_arg);
                    prune_dead_const(&mut moved_else, raw_e, false_arg);
                    new_vregs.push(VirtualRegister {
                        id: sel_vreg,
                        scalar_type,
                        class: gpr64_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: sel_inst_id,
                            operand: 0,
                        },
                        entry_fixed_view: None,
                        definition_site: None,
                    });
                    select_insts.push(SelectedInstruction {
                        id: sel_inst_id,
                        kind: mat_kind,
                        constraint: keys.materialize_boolean,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: sel_vreg,
                            access: RegisterOperandAccess::Def,
                            class: gpr64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (nzcv_units.to_vec()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: select_provenance.clone(),
                    });
                } else {
                    new_vregs.push(VirtualRegister {
                        id: sel_vreg,
                        scalar_type,
                        class: gpr64_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: sel_inst_id,
                            operand: 2,
                        },
                        entry_fixed_view: None,
                        definition_site: None,
                    });
                    select_insts.push(SelectedInstruction {
                        id: sel_inst_id,
                        kind: SelectedInstructionKind::SelectI64 { condition: cond },
                        constraint: select_key,
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: true_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: false_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 2,
                                virtual_register: sel_vreg,
                                access: RegisterOperandAccess::Def,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: (nzcv_units.to_vec()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: select_provenance.clone(),
                    });
                }
                (sel_vreg, is_bool_01)
            };
            then_store.operands[0].virtual_register = stored_vreg;
            removed_mem_insts.push(else_store.id);
            if else_store.operands.len() == 2 {
                removed_scratch_vregs.push(else_store.operands[1].virtual_register);
            }
            merge_provenance_data(&mut then_store.provenance, else_store.provenance);
            select_insts.push(then_store);
            sunk_store_forward = Some((
                sunk_slot,
                sunk_off,
                sunk_width,
                scalar_type,
                stored_vreg,
                stored_is_bool_01,
            ));
        }

        // If `join_idx` had only the two diamond edges entering it (pred_counts == 2),
        // it now has a single predecessor (`header_idx`): eliminate its BlockParameters
        // so `merge_single_predecessor_blocks` immediately fuses `join_idx` into `header_idx`,
        // and forward any immediately-following matching local-slot load directly to
        // `stored_vreg` so downstream DCE / dead-store elimination removes the stack slot.
        let join_now_single_pred = pred_counts[join_idx] == 2;
        if join_now_single_pred && join_idx != entry_idx {
            let can_supply_edge_sv = |arg: VirtualRegisterId| -> bool {
                function
                    .virtual_registers
                    .iter()
                    .chain(new_vregs.iter())
                    .find(|r| r.id == arg)
                    .is_some_and(|r| {
                        matches!(
                            r.origin,
                            VirtualRegisterOrigin::EntryParameter { .. }
                                | VirtualRegisterOrigin::BlockParameter { .. }
                                | VirtualRegisterOrigin::InstructionResult { .. }
                                | VirtualRegisterOrigin::InstructionScratch { .. }
                        )
                    })
            };
            let all_subst_safe = new_bindings.iter().all(|b| match b.transport {
                SelectedValueTransport::Unused => true,
                SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } => {
                    !multi_def_vregs.contains(&parameter)
                        && !multi_def_vregs.contains(&argument)
                        && !spill_referenced_vregs.contains(&parameter)
                        && !structural_used_vregs.contains(&parameter)
                        && can_supply_edge_sv(argument)
                }
            });
            if all_subst_safe {
                for b in &mut new_bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = b.transport
                    {
                        param_subst.insert(parameter, argument);
                        b.transport = SelectedValueTransport::Unused;
                    }
                }
            }
            let join_has_settlement = function
                .boundary_settlements
                .iter()
                .any(|s| s.block == join_id);
            if let Some((
                sunk_slot,
                sunk_off,
                sunk_width,
                scalar_type,
                stored_vreg,
                stored_is_bool_01,
            )) = sunk_store_forward
                && !join_has_settlement
                && !multi_def_vregs.contains(&stored_vreg)
                && can_supply_edge_sv(stored_vreg)
            {
                let join_insts = &mut function.blocks[join_idx].instructions;
                let mut drop_indices: Vec<usize> = Vec::new();
                for (ji, inst) in join_insts.iter().enumerate() {
                    if local_frame_load_matches(
                        inst.kind,
                        sunk_slot,
                        sunk_off,
                        sunk_width,
                        stored_is_bool_01,
                    ) {
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && inst.implicit_defs.is_empty()
                            && !inst.provenance.has_any_obligations()
                            && !obligation_mem_insts.contains(&inst.id)
                            && inst.provenance.work.is_empty()
                            && inst.provenance.edges.is_empty()
                        {
                            let dst = inst.operands[0].virtual_register;
                            let other_origin = origin_vregs_by_inst
                                .get(&inst.id)
                                .is_some_and(|regs| regs.has_other_than(dst));
                            if dst != stored_vreg
                                && !multi_def_vregs.contains(&dst)
                                && !spill_referenced_vregs.contains(&dst)
                                && !structural_used_vregs.contains(&dst)
                                && !other_origin
                                && vreg_info.get(&dst) == Some(&(gpr64_class, scalar_type))
                            {
                                param_subst.insert(dst, stored_vreg);
                                removed_mem_insts.push(inst.id);
                                drop_indices.push(ji);
                            }
                        }
                        continue;
                    }
                    if let Some((slot, writes, byte_offset, width)) =
                        inst.kind.direct_frame_access()
                    {
                        if !writes {
                            continue;
                        }
                        if direct_local_ranges_disjoint(
                            sunk_slot,
                            sunk_off,
                            sunk_width,
                            slot,
                            byte_offset,
                            width,
                        ) {
                            continue;
                        }
                        break;
                    }
                    if is_if_convert_pure_kind(&inst.kind)
                        || is_pure_flag_setter(inst)
                        || is_pure_flag_consumer(&inst.kind)
                        || is_pure_flag_updater(&inst.kind)
                    {
                        continue;
                    }
                    break;
                }
                for ji in drop_indices.into_iter().rev() {
                    join_insts.remove(ji);
                }
            }
        }

        if !elided_inst_ids.is_empty() {
            for reg in &mut function.virtual_registers {
                if origin_instruction(reg.origin).is_some_and(|id| elided_inst_ids.contains(&id))
                    && let Some(&(_, new_inst_id, new_operand)) =
                        rehomed_origins.iter().find(|&&(r, _, _)| r == reg.id)
                {
                    rehome_origin_instruction(&mut reg.origin, new_inst_id, new_operand);
                }
            }
        }
        function.virtual_registers.extend(new_vregs);

        let header = &mut function.blocks[header_idx];
        if let Some(cond_vreg) = zero_cmp_vreg {
            header.instructions.extend(moved_then);
            header.instructions.extend(moved_else);
            if select_insts
                .iter()
                .any(|inst| is_pure_flag_consumer(&inst.kind))
            {
                let cmp0 = cmp0_row.expect("checked above");
                let cmp_inst_id = SelectedInstructionId(next_inst_id);
                next_inst_id += 1;
                header.instructions.push(SelectedInstruction {
                    id: cmp_inst_id,
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: cond_vreg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (cmp0.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp0.implicit_defs.as_slice()).into(),
                    clobbers: (cmp0.clobbers.as_slice()).into(),
                    provenance: select_provenance.clone(),
                });
            }
            header.instructions.extend(select_insts);
        } else {
            let trailing_flag_group = trailing_flag_group_start
                .map(|start| header.instructions.split_off(start))
                .unwrap_or_default();
            header.instructions.extend(moved_then);
            header.instructions.extend(moved_else);
            header.instructions.extend(trailing_flag_group);
            header.instructions.extend(select_insts);
        }

        header.terminator = SelectedTerminator::Jump {
            instruction: SelectedInstruction {
                id: branch_id,
                kind: SelectedInstructionKind::Jump,
                constraint: keys.jump,
                operands: Default::default(),
                implicit_uses: (jump_implicit_uses.to_vec()).into(),
                implicit_defs: (jump_implicit_defs.to_vec()).into(),
                clobbers: (jump_clobbers.to_vec()).into(),
                provenance: merged_prov,
            },
            successor: selected_instructions::SelectedSuccessor {
                role: join_role,
                psi_edge: join_psi_edge,
                block: join_id,
                source_target: join_source_target,
                bindings: new_bindings,
                structural_bindings: join_structural_bindings,
                structural_case: None,
                work: then_path_work,
            },
        };

        for &idx in then_blocks.iter().chain(else_blocks.iter()) {
            removed[idx] = true;
            touched[idx] = true;
        }
        touched[header_idx] = true;
        touched[join_idx] = true;
        pred_counts[join_idx] = pred_counts[join_idx].saturating_sub(1);
        changed = true;
    }

    if !changed {
        return false;
    }

    if !param_subst.is_empty() {
        replace_vreg_uses(function, param_subst, &mut next_value_id);
        function
            .virtual_registers
            .retain(|r| !param_subst.contains_key(&r.id));
    }
    if !removed_scratch_vregs.is_empty() {
        function
            .virtual_registers
            .retain(|r| !removed_scratch_vregs.contains(&r.id));
    }
    if !removed_mem_insts.is_empty() {
        function
            .memory_accesses
            .retain(|a| !removed_mem_insts.contains(&a.instruction));
    }

    if removed.iter().any(|&r| r) {
        let kept: Vec<SelectedBlock> = function
            .blocks
            .iter()
            .enumerate()
            .filter(|&(i, _)| !removed[i])
            .map(|(_, b)| b.clone())
            .collect();
        function.blocks = SelectedBlocks::from(kept);
    }

    true
}

pub(super) use super::flag_reuse::fold_select_flag_reuse;

fn resolve_subst_vreg(
    subst: &TrackedVregMap<VirtualRegisterId>,
    mut vreg: VirtualRegisterId,
) -> VirtualRegisterId {
    for _ in 0..subst.values.len() {
        if let Some(&next) = subst.get(&vreg) {
            vreg = next;
        } else {
            break;
        }
    }
    vreg
}

fn collect_resolved_subst_targets(subst: &TrackedVregMap<VirtualRegisterId>) -> StampSet {
    let mut targets = StampSet::new();
    for &value_vreg in subst.values() {
        targets.insert(resolve_subst_vreg(subst, value_vreg).0);
    }
    targets
}

fn direct_local_ranges_disjoint(
    sunk_slot: LocalStorageSlotId,
    sunk_off: u32,
    sunk_width: u8,
    slot: FrameStorageSlotId,
    byte_offset: u32,
    width: usize,
) -> bool {
    let FrameStorageSlotId::Local(w_slot) = slot else {
        return false;
    };
    if w_slot != sunk_slot {
        return true;
    }
    let Ok(w_width) = u64::try_from(width) else {
        return false;
    };
    let sunk_start = u64::from(sunk_off);
    let sunk_end = sunk_start + u64::from(sunk_width);
    let write_start = u64::from(byte_offset);
    let Some(write_end) = write_start.checked_add(w_width) else {
        return false;
    };
    write_end <= sunk_start || sunk_end <= write_start
}

#[cfg(test)]
mod subst_target_set_tests {
    use super::*;
    use operation_operands::values::ValueBinding;

    #[test]
    fn resolved_subst_targets_tracks_chain_endpoints_in_linear_time() {
        let mut subst: TrackedVregMap<VirtualRegisterId> = TrackedVregMap::new();
        subst.insert(VirtualRegisterId(1), VirtualRegisterId(2));
        subst.insert(VirtualRegisterId(2), VirtualRegisterId(3));
        subst.insert(VirtualRegisterId(3), VirtualRegisterId(7));
        subst.insert(VirtualRegisterId(5), VirtualRegisterId(9));
        let targets = collect_resolved_subst_targets(&subst);
        assert!(targets.contains(7));
        assert!(targets.contains(9));
        assert!(!targets.contains(1));
        assert!(!targets.contains(2));
        assert!(!targets.contains(3));
        assert!(!targets.contains(5));
    }

    #[test]
    fn direct_local_ranges_disjoint_refuses_u32_max_overflow_overlap() {
        let slot_a = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        };
        let slot_b = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(2).unwrap(),
        };
        // Positive cases: distinct local slots or adjacent non-overlapping ranges.
        assert!(direct_local_ranges_disjoint(
            slot_a,
            8,
            8,
            FrameStorageSlotId::Local(slot_b),
            8,
            8,
        ));
        assert!(direct_local_ranges_disjoint(
            slot_a,
            8,
            8,
            FrameStorageSlotId::Local(slot_a),
            0,
            8,
        ));
        assert!(direct_local_ranges_disjoint(
            slot_a,
            0,
            8,
            FrameStorageSlotId::Local(slot_a),
            8,
            8,
        ));
        // Negative cases: overlapping at u32::MAX must not saturate to false disjointness.
        assert!(!direct_local_ranges_disjoint(
            slot_a,
            u32::MAX,
            8,
            FrameStorageSlotId::Local(slot_a),
            u32::MAX,
            8,
        ));
        assert!(!direct_local_ranges_disjoint(
            slot_a,
            u32::MAX - 4,
            8,
            FrameStorageSlotId::Local(slot_a),
            u32::MAX - 2,
            4,
        ));
    }

    #[test]
    fn small_vreg_set_inline_overflow_and_symmetric_difference() {
        let mut a = SmallVregSet::new();
        let mut b = SmallVregSet::new();
        for id in [7u32, 2, 5, 2, 9] {
            a.insert(VirtualRegisterId(id));
        }
        assert!(a.overflow.is_empty());
        assert_eq!(
            a.as_slice(),
            &[
                VirtualRegisterId(2),
                VirtualRegisterId(5),
                VirtualRegisterId(7),
                VirtualRegisterId(9),
            ]
        );
        for id in [9u32, 5, 2, 7] {
            b.insert(VirtualRegisterId(id));
        }
        assert!(!a.has_symmetric_difference(&b));
        assert!(a.all_symmetric_difference(&b, |_| false));

        // Spill past SMALL_VREG_INLINE_CAP (8) while inserting out of order and with duplicates.
        for id in [100u32, 50, 1, 80, 60, 40, 30, 50, 20] {
            a.insert(VirtualRegisterId(id));
        }
        assert!(!a.overflow.is_empty());
        assert_eq!(a.len(), 12);
        assert!(a.as_slice().windows(2).all(|w| w[0] < w[1]));
        assert!(a.contains(&VirtualRegisterId(1)));
        assert!(a.contains(&VirtualRegisterId(100)));
        assert!(!a.contains(&VirtualRegisterId(99)));

        // Symmetric difference against b = {2, 5, 7, 9} is {1, 20, 30, 40, 50, 60, 80, 100}.
        assert!(a.has_symmetric_difference(&b));
        let mut seen = Vec::new();
        assert!(a.all_symmetric_difference(&b, |v| {
            seen.push(v.0);
            true
        }));
        assert_eq!(seen, vec![1, 20, 30, 40, 50, 60, 80, 100]);
        assert!(!a.all_symmetric_difference(&b, |v| v.0 != 60));
    }

    #[test]
    fn small_vreg_remap_inline_overwrite_and_overflow() {
        let mut remap = SmallVregRemap::new();
        remap.insert(VirtualRegisterId(1000), VirtualRegisterId(2000));
        remap.insert(VirtualRegisterId(1001), VirtualRegisterId(2001));
        remap.insert(VirtualRegisterId(1000), VirtualRegisterId(3000));
        assert!(remap.overflow.is_empty());
        assert_eq!(
            remap.get(VirtualRegisterId(1000)),
            Some(VirtualRegisterId(3000))
        );
        assert_eq!(
            remap.get(VirtualRegisterId(1001)),
            Some(VirtualRegisterId(2001))
        );
        assert_eq!(remap.get(VirtualRegisterId(999)), None);

        // Spill past inline capacity (8) and verify lookup + overwrite in overflow mode.
        for i in 2u32..12u32 {
            remap.insert(VirtualRegisterId(1000 + i), VirtualRegisterId(2000 + i));
        }
        assert!(!remap.overflow.is_empty());
        remap.insert(VirtualRegisterId(1011), VirtualRegisterId(9999));
        assert_eq!(
            remap.get(VirtualRegisterId(1000)),
            Some(VirtualRegisterId(3000))
        );
        assert_eq!(
            remap.get(VirtualRegisterId(1010)),
            Some(VirtualRegisterId(2010))
        );
        assert_eq!(
            remap.get(VirtualRegisterId(1011)),
            Some(VirtualRegisterId(9999))
        );
        assert_eq!(remap.get(VirtualRegisterId(5555)), None);
    }

    fn test_i64_scalar() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).expect("i64"))
    }

    fn test_vreg(
        id: u32,
        class: RegisterClassId,
        origin: VirtualRegisterOrigin,
    ) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: test_i64_scalar(),
            class,
            origin,
            entry_fixed_view: None,
            definition_site: None,
        }
    }

    fn test_function(
        virtual_registers: Vec<VirtualRegister>,
        boundary_settlements: Vec<selected_instructions::SelectedBoundarySettlement>,
        blocks: Vec<SelectedBlock>,
    ) -> SelectedFunction {
        SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance {
                    operations: Vec::new(),
                    edges: Vec::new(),
                },
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements,
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(blocks),
        }
    }

    #[test]
    fn return_diamond_refuses_arm_boundary_settlements_and_unclaimed_edge_work() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_arm64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();

        let make_return_diamond = |unclaimed_edge_work: bool, settlement_in_then: bool| {
            let taken_edge = semantic_vocabulary::EdgeId::new(1).unwrap();
            let other_edge = semantic_vocabulary::EdgeId::new(9).unwrap();
            let taken_work = vec![operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Edge(if unclaimed_edge_work {
                    other_edge
                } else {
                    taken_edge
                }),
                units: 1,
            }];
            let header = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                        clobbers: (br_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(taken_edge),
                        block: SelectedBlockId(1),
                        source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: taken_work,
                    },
                    when_zero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let then_block = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(10),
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
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: ret_row.operands[0].fixed_view,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(3).unwrap(),
                },
            };
            let else_block = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(20),
                    },
                    constraint: keys.materialize_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(2),
                        access: RegisterOperandAccess::Def,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(2),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: ret_row.operands[0].fixed_view,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(4).unwrap(),
                },
            };
            let settlements = if settlement_in_then {
                vec![selected_instructions::SelectedBoundarySettlement {
                    block: SelectedBlockId(1),
                    instruction_index: 0,
                    settlement:
                        selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                            edge: semantic_vocabulary::EdgeId::new(3).unwrap(),
                            execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                                target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                            ),
                            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                            source: ValueId::new(1).unwrap(),
                        },
                }]
            } else {
                Vec::new()
            };
            test_function(
                vec![
                    test_vreg(
                        0,
                        gpr,
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                    ),
                    test_vreg(
                        1,
                        gpr,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(3),
                            source_value: ValueId::new(2).unwrap(),
                        },
                    ),
                    test_vreg(
                        2,
                        gpr,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(5),
                            source_value: ValueId::new(3).unwrap(),
                        },
                    ),
                ],
                settlements,
                vec![header, then_block, else_block],
            )
        };

        let mut clean = make_return_diamond(false, false);
        assert!(
            if_convert_diamonds(&mut clean, &env, &keys, gpr),
            "return diamond with claimed edge work should convert"
        );

        let mut unclaimed_work = make_return_diamond(true, false);
        assert!(
            !if_convert_diamonds(&mut unclaimed_work, &env, &keys, gpr),
            "must refuse return diamond when taken edge work settles an unclaimed site"
        );

        let mut with_settlement = make_return_diamond(false, true);
        assert!(
            !if_convert_diamonds(&mut with_settlement, &env, &keys, gpr),
            "must refuse return diamond when a return arm holds a boundary settlement"
        );
    }

    #[test]
    fn diamond_refuses_zero_cmp_branch_when_join_reads_live_flags() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_arm64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let br_nz_key = keys.branch_if_zero.expect("aarch64 cbnz");
        let br_nz_row = env.constraint(br_nz_key).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
        let jump_row = env.constraint(keys.jump).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();

        let make_diamond = |join_reads_flags: bool| {
            let header = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(1),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::BranchIfNonZeroI64,
                        constraint: br_nz_key,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (br_nz_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (br_nz_row.implicit_defs.as_slice()).into(),
                        clobbers: (br_nz_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_zero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let then_block = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(11),
                    },
                    constraint: keys.materialize_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(2),
                        access: RegisterOperandAccess::Def,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: operation_operands::values::ValueBinding {
                                argument: ValueId::new(3).unwrap(),
                                parameter: ValueId::new(5).unwrap(),
                                scalar_type: test_i64_scalar(),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: VirtualRegisterId(2),
                                parameter: VirtualRegisterId(4),
                            },
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let else_block = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(22),
                    },
                    constraint: keys.materialize_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(3),
                        access: RegisterOperandAccess::Def,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: operation_operands::values::ValueBinding {
                                argument: ValueId::new(4).unwrap(),
                                parameter: ValueId::new(5).unwrap(),
                                scalar_type: test_i64_scalar(),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: VirtualRegisterId(3),
                                parameter: VirtualRegisterId(4),
                            },
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let join_insts = if join_reads_flags {
                vec![SelectedInstruction {
                    id: SelectedInstructionId(7),
                    kind: SelectedInstructionKind::MaterializeBooleanEqual,
                    constraint: keys.materialize_boolean,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(5),
                        access: RegisterOperandAccess::Def,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (mat_bool_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_bool_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_bool_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }]
            } else {
                Vec::new()
            };
            let join_block = SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
                instructions: join_insts,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(8),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: if join_reads_flags {
                                VirtualRegisterId(5)
                            } else {
                                VirtualRegisterId(4)
                            },
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: ret_row.operands[0].fixed_view,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
                },
            };
            test_function(
                vec![
                    test_vreg(
                        0,
                        gpr,
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                    ),
                    test_vreg(
                        1,
                        gpr,
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(2).unwrap(),
                            parameter_index: 1,
                        },
                    ),
                    test_vreg(
                        2,
                        gpr,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(3),
                            source_value: ValueId::new(3).unwrap(),
                        },
                    ),
                    test_vreg(
                        3,
                        gpr,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(5),
                            source_value: ValueId::new(4).unwrap(),
                        },
                    ),
                    test_vreg(
                        4,
                        gpr,
                        VirtualRegisterOrigin::BlockParameter {
                            block: SelectedBlockId(3),
                            source_value: ValueId::new(5).unwrap(),
                            parameter_index: 0,
                        },
                    ),
                    test_vreg(
                        5,
                        gpr,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(7),
                            source_value: ValueId::new(6).unwrap(),
                        },
                    ),
                ],
                Vec::new(),
                vec![header, then_block, else_block, join_block],
            )
        };

        let mut flags_dead = make_diamond(false);
        assert!(
            if_convert_diamonds(&mut flags_dead, &env, &keys, gpr),
            "BranchIfNonZeroI64 diamond should convert when join does not read live flags"
        );

        let mut flags_live = make_diamond(true);
        assert!(
            !if_convert_diamonds(&mut flags_live, &env, &keys, gpr),
            "must refuse BranchIfNonZeroI64 diamond when join reads live-on-entry flags"
        );
    }

    #[test]
    fn triangle_refuses_single_arm_mdef_defined_only_in_trailing_flag_group() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_arm64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let jump_row = env.constraint(keys.jump).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();

        let make_triangle = |def_after_compare: bool| {
            let cmp = SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: keys.compare_i64_zero,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Use,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                clobbers: (cmp_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            };
            let init_mdef = SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(1),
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
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            };
            let header_insts = if def_after_compare {
                vec![cmp, init_mdef]
            } else {
                vec![init_mdef, cmp]
            };
            let header = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: header_insts,
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                        clobbers: (br_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_zero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let then_block = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(2),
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
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let join_block = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: ret_row.operands[0].fixed_view,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(4).unwrap(),
                },
            };
            test_function(
                vec![
                    test_vreg(
                        0,
                        gpr,
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                    ),
                    test_vreg(
                        1,
                        gpr,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(2),
                            source_value: ValueId::new(2).unwrap(),
                        },
                    ),
                ],
                Vec::new(),
                vec![header, then_block, join_block],
            )
        };

        let mut before_compare = make_triangle(false);
        assert!(
            if_convert_diamonds(&mut before_compare, &env, &keys, gpr),
            "triangle should convert when single-arm mdef is defined before trailing flag group"
        );

        let mut in_trailing_group = make_triangle(true);
        assert!(
            !if_convert_diamonds(&mut in_trailing_group, &env, &keys, gpr),
            "must refuse triangle when single-arm mdef is only defined inside trailing flag group"
        );
    }

    #[test]
    fn shared_mdef_copy_elision_preserves_pre_branch_value_across_war_overwrite() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_arm64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let jump_row = env.constraint(keys.jump).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();

        let op = |idx: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
            operand: idx,
            virtual_register: VirtualRegisterId(reg),
            access,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_mat = |id: u32, dst: u32, val: u128| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(val),
            },
            constraint: keys.materialize_i64,
            operands: (vec![op(0, dst, RegisterOperandAccess::Def)]).into(),
            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let mk_jump_term =
            |id: u32, target: u32, src_blk: u64, edge: u64| SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(id),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                    clobbers: (jump_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(edge).unwrap()),
                    block: SelectedBlockId(target),
                    source_target: semantic_vocabulary::BlockId::new(src_blk).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            };

        // Header defines d1 = 5, d2 = 99, then branches on v0.
        let header = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
            instructions: vec![
                mk_mat(1, 1, 5),
                mk_mat(2, 2, 99),
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: (vec![op(0, 0, RegisterOperandAccess::Use)]).into(),
                    implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: keys.conditional_branch,
                    operands: Default::default(),
                    implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                    clobbers: (br_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        // Then arm: d2 = CopyI64(d1) (reads pre-branch d1 = 5), then d1 = 10.
        let then_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
            instructions: vec![
                SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: keys.copy_i64,
                    operands: (vec![
                        op(0, 1, RegisterOperandAccess::Use),
                        op(1, 2, RegisterOperandAccess::Def),
                    ])
                    .into(),
                    implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                    clobbers: (copy_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                mk_mat(6, 1, 10),
            ],
            terminator: mk_jump_term(7, 3, 4, 3),
        };
        // Else arm: d1 = 20 (d2 remains 99).
        let else_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
            instructions: vec![mk_mat(8, 1, 20)],
            terminator: mk_jump_term(9, 3, 4, 4),
        };
        let join_block = SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(10),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: keys.return_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(2),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: ret_row.operands[0].fixed_view,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                    clobbers: (ret_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
            },
        };

        let mut func = test_function(
            vec![
                test_vreg(
                    0,
                    gpr,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                ),
                test_vreg(
                    1,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: ValueId::new(2).unwrap(),
                    },
                ),
                test_vreg(
                    2,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(3).unwrap(),
                    },
                ),
            ],
            Vec::new(),
            vec![header, then_block, else_block, join_block],
        );

        assert!(if_convert_diamonds(&mut func, &env, &keys, gpr));
        let insts = &func.blocks[0].instructions;
        let sel_d1_idx = insts
            .iter()
            .position(|inst| {
                matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. })
                    && inst.operands[2].virtual_register == VirtualRegisterId(1)
            })
            .expect("expected SelectI64 defining d1");
        let sel_d2_idx = insts
            .iter()
            .position(|inst| {
                matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. })
                    && inst.operands[2].virtual_register == VirtualRegisterId(2)
            })
            .expect("expected SelectI64 defining d2");
        assert!(sel_d1_idx < sel_d2_idx);
        let d2_true_src = insts[sel_d2_idx].operands[0].virtual_register;
        assert_ne!(
            d2_true_src,
            VirtualRegisterId(1),
            "SelectI64 for d2 must read a saved pre-branch copy, not d1 after SelectI64 overwrote d1"
        );
        assert!(
            insts[..sel_d1_idx].iter().any(|inst| {
                inst.kind == SelectedInstructionKind::CopyI64
                    && inst.operands[0].virtual_register == VirtualRegisterId(1)
                    && inst.operands[1].virtual_register == d2_true_src
            }),
            "pre-branch CopyI64(d1 -> fresh) must execute before SelectI64 overwrites d1"
        );
    }

    #[test]
    fn diamond_refuses_substituting_multidef_or_spilled_join_parameter() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_arm64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let jump_row = env.constraint(keys.jump).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();

        let op = |idx: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
            operand: idx,
            virtual_register: VirtualRegisterId(reg),
            access,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_mat = |id: u32, dst: u32, val: u128| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(val),
            },
            constraint: keys.materialize_i64,
            operands: (vec![op(0, dst, RegisterOperandAccess::Def)]).into(),
            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let build_case = |redef_arg_in_join: bool, spill_param: bool| {
            let arg_v = VirtualRegisterId(1);
            let param_v = VirtualRegisterId(2);
            let mk_binding = || {
                vec![SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        argument: ValueId::new(2).unwrap(),
                        parameter: ValueId::new(3).unwrap(),
                        scalar_type: test_i64_scalar(),
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: arg_v,
                        parameter: param_v,
                    },
                }]
            };
            let header = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: vec![
                    mk_mat(1, 1, 5),
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: (vec![op(0, 0, RegisterOperandAccess::Use)]).into(),
                        implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                        clobbers: (cmp_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                        clobbers: (br_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_zero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let then_block = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                        bindings: mk_binding(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let else_block = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                        bindings: mk_binding(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let join_insts = if redef_arg_in_join {
                vec![mk_mat(6, 1, 999)]
            } else {
                Vec::new()
            };
            let join_block = SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
                instructions: join_insts,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(7),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: param_v,
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: ret_row.operands[0].fixed_view,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
                },
            };
            let mut func = test_function(
                vec![
                    test_vreg(
                        0,
                        gpr,
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                    ),
                    test_vreg(
                        1,
                        gpr,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: ValueId::new(2).unwrap(),
                        },
                    ),
                    test_vreg(
                        2,
                        gpr,
                        VirtualRegisterOrigin::BlockParameter {
                            block: SelectedBlockId(3),
                            source_value: ValueId::new(3).unwrap(),
                            parameter_index: 0,
                        },
                    ),
                ],
                Vec::new(),
                vec![header, then_block, else_block, join_block],
            );
            if spill_param {
                std::sync::Arc::make_mut(&mut func.contracts)
                    .local_storage_slots
                    .push(selected_instructions::SelectedLocalStorageSlot {
                        id: LocalStorageSlotId::Spill { register: param_v },
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(
                            LocalStorageSlotId::Spill { register: param_v },
                        ),
                    });
            }
            func
        };

        // Positive twin: single-def non-spilled argument substitutes into join param.
        let mut clean = build_case(false, false);
        assert!(if_convert_diamonds(&mut clean, &env, &keys, gpr));
        assert!(
            !clean
                .virtual_registers
                .iter()
                .any(|r| r.id == VirtualRegisterId(2)),
            "clean single-def join param should substitute and be removed"
        );

        // Negative twin 1: multi-def argument redefined in join must NOT be substituted.
        let mut multidef = build_case(true, false);
        assert!(if_convert_diamonds(&mut multidef, &env, &keys, gpr));
        assert_eq!(
            terminator_instruction(&multidef.blocks[1].terminator).operands[0].virtual_register,
            VirtualRegisterId(2),
            "join return must keep BlockParameter v2 instead of reading post-redef multi-def v1"
        );

        // Negative twin 2: spill-referenced join param must NOT be substituted/deleted.
        let mut spilled = build_case(false, true);
        assert!(if_convert_diamonds(&mut spilled, &env, &keys, gpr));
        assert!(
            spilled
                .virtual_registers
                .iter()
                .any(|r| r.id == VirtualRegisterId(2)),
            "spill-referenced join param must remain in virtual_registers"
        );
    }

    #[test]
    fn diamond_preserves_jump_work_without_doubling_and_rejects_mismatched_jump_work() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_arm64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let jump_row = env.constraint(keys.jump).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();

        let mk_work_prov = |op_raw: u64, units: u64| {
            let op_id = semantic_vocabulary::OperationId::new(op_raw).unwrap();
            let mut prov = SelectedInstructionProvenance::default();
            prov.operations.push(op_id);
            prov.work
                .push(operation_evidence::provenance::WorkSettlement {
                    site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                    units,
                });
            prov
        };

        let build_case = |else_units: u64| {
            let header = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                        clobbers: (br_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_zero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let then_block = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: mk_work_prov(10, 1),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let else_block = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: mk_work_prov(20, else_units),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let join_block = SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
                },
            };
            test_function(
                vec![test_vreg(
                    0,
                    gpr,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                )],
                Vec::new(),
                vec![header, then_block, else_block, join_block],
            )
        };

        // Positive twin: equal jump work (1 vs 1 on distinct sites) converts without doubling to 2.
        let mut equal_work = build_case(1);
        assert!(if_convert_diamonds(&mut equal_work, &env, &keys, gpr));
        let jump_prov = &terminator_instruction(&equal_work.blocks[0].terminator).provenance;
        assert!(jump_prov.work_settles_only_claimed_sites());
        assert_eq!(
            work_units(&jump_prov.work),
            1,
            "merging then and else jump work must not double total settled work units"
        );

        // Negative twin: mismatched jump work (1 vs 2) must refuse diamond conversion.
        let mut mismatched_work = build_case(2);
        assert!(
            !if_convert_diamonds(&mut mismatched_work, &env, &keys, gpr),
            "mismatched then vs else jump instruction work must block diamond conversion"
        );

        // Negative twin 2: `inlined_obligations` on header branch must block diamond conversion.
        let mut branch_inlined_obl = build_case(1);
        cleanup::term_prov_mut(&mut branch_inlined_obl.blocks[0].terminator)
            .push_inlined_obligation(
                semantic_vocabulary::MachineId::new(9).unwrap(),
                semantic_vocabulary::ObligationId::new(1).unwrap(),
            );
        assert!(
            !if_convert_diamonds(&mut branch_inlined_obl, &env, &keys, gpr),
            "branch carrying inlined_obligations must block diamond conversion"
        );

        // Negative twin 3: `inlined_obligations` on arm jump must block following the arm chain.
        let mut arm_inlined_obl = build_case(1);
        cleanup::term_prov_mut(&mut arm_inlined_obl.blocks[1].terminator).push_inlined_obligation(
            semantic_vocabulary::MachineId::new(9).unwrap(),
            semantic_vocabulary::ObligationId::new(2).unwrap(),
        );
        assert!(
            !if_convert_diamonds(&mut arm_inlined_obl, &env, &keys, gpr),
            "arm jump carrying inlined_obligations must block diamond conversion"
        );

        // Positive twin 2: one arm's Jump carries folded Operation work while the other arm's
        // Jump carries none, and the work-bearing arm has a surviving pure instruction.
        // Conversion re-homes the folded Operation work onto that arm instruction without
        // dropping or doubling work.
        let mut rehomed = build_case(1);
        cleanup::term_prov_mut(&mut rehomed.blocks[1].terminator).clear_work();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let scratch_vreg = VirtualRegisterId(1);
        rehomed.virtual_registers.push(test_vreg(
            scratch_vreg.0,
            gpr,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(6),
                operand: 0,
            },
        ));
        rehomed.blocks[2].instructions.push(SelectedInstruction {
            id: SelectedInstructionId(6),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(7),
            },
            constraint: keys.materialize_i64,
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: scratch_vreg,
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        });
        assert!(
            if_convert_diamonds(&mut rehomed, &env, &keys, gpr),
            "single-arm folded Operation jump work should re-home onto the surviving arm instruction"
        );
        let moved_mat = rehomed.blocks[0]
            .instructions
            .iter()
            .find(|inst| inst.id == SelectedInstructionId(6))
            .expect("else arm instruction should be moved into header");
        assert!(moved_mat.provenance.work_settles_only_claimed_sites());
        assert_eq!(moved_mat.provenance.work.len(), 1);
        assert_eq!(moved_mat.provenance.work[0].units, 1);
        assert!(
            cleanup::term_prov_mut(&mut rehomed.blocks[0].terminator)
                .work
                .is_empty(),
            "re-homed arm jump work must not also remain on the header terminator"
        );
    }

    #[test]
    fn resolve_subst_vreg_resolves_chains_longer_than_eight_hops() {
        let mut subst = TrackedVregMap::new();
        for hop in 1u32..=12 {
            subst.insert(VirtualRegisterId(hop), VirtualRegisterId(hop - 1));
        }
        assert_eq!(
            resolve_subst_vreg(&subst, VirtualRegisterId(12)),
            VirtualRegisterId(0),
            "substitution chains deeper than 8 hops must resolve to the root register"
        );
    }

    #[test]
    fn if_convert_guards_early_clobber_and_structural_case_payload_param_subst() {
        use register_environment::baseline_target_register_environment;
        use target::NativeTarget;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let jump_row = env.constraint(keys.jump).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();
        let gpr = mat_row.operands[0].class;

        let build_diamond = |early_clobber_arm: bool, use_param_in_case_payload: bool| {
            let mat_then_op = SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(1),
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            };
            let mat_else_op = SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(2),
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            };
            let join_param = VirtualRegisterId(3);
            let make_binding = |arg: VirtualRegisterId, arg_val: u64| {
                selected_instructions::SelectedValueBinding {
                    semantic: ValueBinding {
                        argument: ValueId::new(arg_val).unwrap(),
                        parameter: ValueId::new(10).unwrap(),
                        scalar_type: ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                        ),
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: arg,
                        parameter: join_param,
                    },
                }
            };
            let header = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::BranchIfNonZeroI64,
                        constraint: keys.conditional_branch,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: early_clobber_arm,
                        }])
                        .into(),
                        implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                        clobbers: (br_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_zero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let then_block = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(11),
                    },
                    constraint: keys.materialize_i64,
                    operands: (vec![mat_then_op]).into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                        bindings: vec![make_binding(VirtualRegisterId(1), 2)],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let else_block = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(22),
                    },
                    constraint: keys.materialize_i64,
                    operands: (vec![mat_else_op]).into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                        bindings: vec![make_binding(VirtualRegisterId(2), 3)],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let join_block = SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
                instructions: Vec::new(),
                terminator: if use_param_in_case_payload {
                    SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(6),
                            kind: SelectedInstructionKind::Jump,
                            constraint: keys.jump,
                            operands: Default::default(),
                            implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                            clobbers: (jump_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: selected_instructions::SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(semantic_vocabulary::EdgeId::new(5).unwrap()),
                            block: SelectedBlockId(4),
                            source_target: semantic_vocabulary::BlockId::new(5).unwrap(),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: Some(
                                selected_instructions::SelectedStructuralCaseEdge {
                                    source:
                                        selected_instructions::SelectedCaseDispatchSource::Borrowed {
                                            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                                            pointer: join_param,
                                            byte_size: 8,
                                        },
                                    case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                                    case_tag: 0,
                                    payloads: Vec::new(),
                                    cleanup_actions: Vec::new(),
                                },
                            ),
                            work: Vec::new(),
                        },
                    }
                } else {
                    SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(6),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                            clobbers: (ret_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
                    }
                },
            };
            let mut blocks = vec![header, then_block, else_block, join_block];
            let vregs = vec![
                test_vreg(
                    0,
                    gpr,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                ),
                test_vreg(
                    1,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(2).unwrap(),
                    },
                ),
                test_vreg(
                    2,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(4),
                        source_value: ValueId::new(3).unwrap(),
                    },
                ),
                test_vreg(
                    3,
                    gpr,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(3),
                        parameter_index: 0,
                        source_value: ValueId::new(10).unwrap(),
                    },
                ),
            ];
            if use_param_in_case_payload {
                blocks.push(SelectedBlock {
                    id: SelectedBlockId(4),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(5).unwrap(),
                    ),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(7),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                            clobbers: (ret_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: semantic_vocabulary::EdgeId::new(6).unwrap(),
                    },
                });
            }
            test_function(vregs, Vec::new(), blocks)
        };

        // Negative: early_clobber operand in an arm instruction blocks diamond conversion.
        let mut early_clobber = build_diamond(true, false);
        assert!(
            !if_convert_diamonds(&mut early_clobber, &env, &keys, gpr),
            "early_clobber operand in arm instruction must block if-conversion"
        );

        // Positive + structural-transport guard: diamond converts, but join_param (v3) is NOT
        // substituted away because it is referenced by a downstream structural case dispatch.
        let mut structural = build_diamond(false, true);
        assert!(if_convert_diamonds(&mut structural, &env, &keys, gpr));
        assert!(
            structural
                .virtual_registers
                .iter()
                .any(|r| r.id == VirtualRegisterId(3)),
            "block parameter used in structural case transport must remain declared and bound"
        );
    }

    #[test]
    fn if_convert_guards_header_boundary_settlements_at_trailing_flag_group() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_arm64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
        let gpr = cmp0_row.operands[0].class;
        let cb_row = env.constraint(keys.conditional_branch).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let jump_row = env.constraint(keys.jump).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();

        let mk_settlement =
            |instruction_index: u32| selected_instructions::SelectedBoundarySettlement {
                block: SelectedBlockId(0),
                instruction_index,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: ValueId::new(1).unwrap(),
                    },
            };

        let build_diamond = |return_diamond: bool, header_settlement_idx: Option<u32>| {
            let header = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(7),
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
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (cmp0_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (cmp0_row.implicit_defs.as_slice()).into(),
                        clobbers: (cmp0_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (cb_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (cb_row.implicit_defs.as_slice()).into(),
                        clobbers: (cb_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_zero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let then_block = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(1),
                    },
                    constraint: keys.materialize_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(2),
                        access: RegisterOperandAccess::Def,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: if return_diamond {
                    SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(4),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                            clobbers: (ret_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: semantic_vocabulary::EdgeId::new(3).unwrap(),
                    }
                } else {
                    SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(4),
                            kind: SelectedInstructionKind::Jump,
                            constraint: keys.jump,
                            operands: Default::default(),
                            implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                            clobbers: (jump_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: selected_instructions::SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                            block: SelectedBlockId(3),
                            source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                    }
                },
            };
            let else_block = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(2),
                    },
                    constraint: keys.materialize_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(3),
                        access: RegisterOperandAccess::Def,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: if return_diamond {
                    SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(6),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                            clobbers: (ret_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: semantic_vocabulary::EdgeId::new(4).unwrap(),
                    }
                } else {
                    SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(6),
                            kind: SelectedInstructionKind::Jump,
                            constraint: keys.jump,
                            operands: Default::default(),
                            implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                            clobbers: (jump_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: selected_instructions::SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                            block: SelectedBlockId(3),
                            source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                    }
                },
            };
            let mut blocks = vec![header, then_block, else_block];
            if !return_diamond {
                blocks.push(SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(4).unwrap(),
                    ),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(7),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                            clobbers: (ret_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
                    },
                });
            }
            let vregs = vec![
                test_vreg(
                    0,
                    gpr,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                ),
                test_vreg(
                    1,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(2).unwrap(),
                    },
                ),
                test_vreg(
                    2,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(3),
                        source_value: ValueId::new(3).unwrap(),
                    },
                ),
                test_vreg(
                    3,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(5),
                        source_value: ValueId::new(4).unwrap(),
                    },
                ),
            ];
            let settlements = header_settlement_idx
                .map(mk_settlement)
                .into_iter()
                .collect();
            test_function(vregs, settlements, blocks)
        };

        for (label, return_diamond) in [("return diamond", true), ("normal diamond", false)] {
            // Positive: header settlement BEFORE trailing_flag_group_start (index 0 < 1) converts cleanly.
            let mut before = build_diamond(return_diamond, Some(0));
            assert!(
                if_convert_diamonds(&mut before, &env, &keys, gpr),
                "{label} with header settlement before trailing_flag_group_start should convert"
            );

            // Negative: header settlement AT trailing_flag_group_start (index 1) must block conversion.
            let mut at_group = build_diamond(return_diamond, Some(1));
            assert!(
                !if_convert_diamonds(&mut at_group, &env, &keys, gpr),
                "{label} with header settlement at trailing_flag_group_start must refuse conversion"
            );
        }
    }
}
