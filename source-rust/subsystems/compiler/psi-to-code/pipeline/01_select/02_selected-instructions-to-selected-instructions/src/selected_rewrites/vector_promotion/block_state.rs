// Defines the compact dense sets/maps (`VregSet`, `VregMap`, `InstSet`, `InstMap`,
// `FlatMap`, `FlatSet`) and `BlockCtx` symbolic state used during per-block vector promotion.

use super::*;

#[derive(Clone, Default)]
pub(super) struct VregSet {
    words: Vec<u64>,             // 64-bit membership bitset indexed by `vreg.0 >> 6`.
    ids: Vec<VirtualRegisterId>, // Insertion-ordered list for deterministic iteration.
}

impl VregSet {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn contains(&self, key: &VirtualRegisterId) -> bool {
        let vreg_index = key.0 as usize;
        let word_index = vreg_index >> 6;
        let bit_mask = 1u64 << (vreg_index & 63);
        self.words
            .get(word_index)
            .is_some_and(|word| (*word & bit_mask) != 0)
    }

    pub(super) fn insert(&mut self, key: VirtualRegisterId) -> bool {
        let vreg_index = key.0 as usize;
        let word_index = vreg_index >> 6;
        if word_index >= self.words.len() {
            self.words.resize(word_index + 1, 0);
        }
        let bit_mask = 1u64 << (vreg_index & 63);
        if (self.words[word_index] & bit_mask) == 0 {
            self.words[word_index] |= bit_mask;
            self.ids.push(key);
            true
        } else {
            false
        }
    }
}

impl IntoIterator for VregSet {
    type Item = VirtualRegisterId;
    type IntoIter = std::vec::IntoIter<VirtualRegisterId>;

    fn into_iter(self) -> Self::IntoIter {
        self.ids.into_iter()
    }
}

#[derive(Clone)]
pub(super) struct VregMap<T> {
    slots: Vec<Option<T>>,
    count: usize,
}

impl<T> Default for VregMap<T> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            count: 0,
        }
    }
}

impl<T> VregMap<T> {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn len(&self) -> usize {
        self.count
    }

    pub(super) fn contains_key(&self, key: &VirtualRegisterId) -> bool {
        self.slots.get(key.0 as usize).is_some_and(Option::is_some)
    }

    pub(super) fn get(&self, key: &VirtualRegisterId) -> Option<&T> {
        self.slots.get(key.0 as usize).and_then(Option::as_ref)
    }

    pub(super) fn insert(&mut self, key: VirtualRegisterId, value: T) {
        let idx = key.0 as usize;
        if idx >= self.slots.len() {
            self.slots.resize_with(idx + 1, || None);
        }
        if self.slots[idx].is_none() {
            self.count += 1;
        }
        self.slots[idx] = Some(value);
    }

    pub(super) fn insert_if_vacant(&mut self, key: VirtualRegisterId, value: T) {
        if !self.contains_key(&key) {
            self.insert(key, value);
        }
    }

    pub(super) fn clear(&mut self) {
        self.slots.clear();
        self.count = 0;
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (VirtualRegisterId, &T)> {
        self.slots
            .iter()
            .enumerate()
            .filter_map(|(i, slot)| slot.as_ref().map(|v| (VirtualRegisterId(i as u32), v)))
    }

    pub(super) fn retain(&mut self, mut f: impl FnMut(VirtualRegisterId, &mut T) -> bool) {
        for (i, slot) in self.slots.iter_mut().enumerate() {
            if let Some(val) = slot
                && !f(VirtualRegisterId(i as u32), val)
            {
                *slot = None;
                self.count -= 1;
            }
        }
    }
}

impl<T: Copy> VregMap<T> {
    pub(super) fn get_or_insert(&mut self, key: VirtualRegisterId, default: T) -> T {
        if let Some(&existing) = self.get(&key) {
            existing
        } else {
            self.insert(key, default);
            default
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct InstSet {
    words: Vec<u64>,
}

impl InstSet {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn contains(&self, key: &SelectedInstructionId) -> bool {
        let instruction_index = key.0 as usize;
        let word_index = instruction_index >> 6;
        let bit_mask = 1u64 << (instruction_index & 63);
        self.words
            .get(word_index)
            .is_some_and(|word| (*word & bit_mask) != 0)
    }

    pub(super) fn insert(&mut self, key: SelectedInstructionId) -> bool {
        let instruction_index = key.0 as usize;
        let word_index = instruction_index >> 6;
        if word_index >= self.words.len() {
            self.words.resize(word_index + 1, 0);
        }
        let bit_mask = 1u64 << (instruction_index & 63);
        let was_present = (self.words[word_index] & bit_mask) != 0;
        self.words[word_index] |= bit_mask;
        !was_present
    }

    pub(super) fn extend<I: IntoIterator<Item = SelectedInstructionId>>(&mut self, iter: I) {
        for key in iter {
            self.insert(key);
        }
    }
}

pub(super) struct InstMapEntry<'a, T> {
    slot: &'a mut Option<T>,
}

impl<'a, T: Default> InstMapEntry<'a, T> {
    pub(super) fn or_default(self) -> &'a mut T {
        self.slot.get_or_insert_with(T::default)
    }
}

#[derive(Clone)]
pub(super) struct InstMap<T> {
    slots: Vec<Option<T>>,
}

impl<T> Default for InstMap<T> {
    fn default() -> Self {
        Self { slots: Vec::new() }
    }
}

impl<T> InstMap<T> {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn contains_key(&self, key: &SelectedInstructionId) -> bool {
        self.slots.get(key.0 as usize).is_some_and(Option::is_some)
    }

    pub(super) fn get(&self, key: &SelectedInstructionId) -> Option<&T> {
        self.slots.get(key.0 as usize).and_then(Option::as_ref)
    }

    pub(super) fn insert(&mut self, key: SelectedInstructionId, value: T) {
        let idx = key.0 as usize;
        if idx >= self.slots.len() {
            self.slots.resize_with(idx + 1, || None);
        }
        self.slots[idx] = Some(value);
    }

    pub(super) fn entry(&mut self, key: SelectedInstructionId) -> InstMapEntry<'_, T> {
        let idx = key.0 as usize;
        if idx >= self.slots.len() {
            self.slots.resize_with(idx + 1, || None);
        }
        InstMapEntry {
            slot: &mut self.slots[idx],
        }
    }

    pub(super) fn clear(&mut self) {
        self.slots.clear();
    }

    pub(super) fn values_mut(&mut self) -> impl Iterator<Item = &mut T> {
        self.slots.iter_mut().filter_map(Option::as_mut)
    }
}

pub(super) type SlotMap<T> = FlatMap<LocalStorageSlotId, T>;

pub(super) struct FlatMapEntry<'a, K, V> {
    entries: &'a mut Vec<(K, V)>,
    key: K,
    pos: Result<usize, usize>,
}

impl<'a, K, V> FlatMapEntry<'a, K, V> {
    pub(super) fn or_insert(self, default: V) -> &'a mut V {
        match self.pos {
            Ok(i) => &mut self.entries[i].1,
            Err(i) => {
                self.entries.insert(i, (self.key, default));
                &mut self.entries[i].1
            }
        }
    }
}

impl<'a, K, V: Default> FlatMapEntry<'a, K, V> {
    pub(super) fn or_default(self) -> &'a mut V {
        match self.pos {
            Ok(i) => &mut self.entries[i].1,
            Err(i) => {
                self.entries.insert(i, (self.key, V::default()));
                &mut self.entries[i].1
            }
        }
    }
}

#[derive(Clone)]
pub(super) struct FlatMap<K, V> {
    entries: Vec<(K, V)>,
}

impl<K, V> Default for FlatMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<K: Ord, V> FlatMap<K, V> {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn contains_key(&self, key: &K) -> bool {
        self.entries.binary_search_by(|(k, _)| k.cmp(key)).is_ok()
    }

    pub(super) fn get(&self, key: &K) -> Option<&V> {
        self.entries
            .binary_search_by(|(k, _)| k.cmp(key))
            .ok()
            .map(|i| &self.entries[i].1)
    }

    pub(super) fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        self.entries
            .binary_search_by(|(k, _)| k.cmp(key))
            .ok()
            .map(|i| &mut self.entries[i].1)
    }

    pub(super) fn insert(&mut self, key: K, value: V) {
        if self
            .entries
            .last()
            .is_none_or(|(last_key, _)| *last_key < key)
        {
            self.entries.push((key, value));
            return;
        }
        match self.entries.binary_search_by(|(k, _)| k.cmp(&key)) {
            Ok(i) => self.entries[i].1 = value,
            Err(i) => self.entries.insert(i, (key, value)),
        }
    }

    pub(super) fn entry(&mut self, key: K) -> FlatMapEntry<'_, K, V> {
        let pos = if self
            .entries
            .last()
            .is_none_or(|(last_key, _)| *last_key < key)
        {
            Err(self.entries.len())
        } else {
            self.entries.binary_search_by(|(k, _)| k.cmp(&key))
        };
        FlatMapEntry {
            entries: &mut self.entries,
            key,
            pos,
        }
    }

    pub(super) fn clear(&mut self) {
        self.entries.clear();
    }

    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(super) fn remove(&mut self, key: &K) -> Option<V> {
        self.entries
            .binary_search_by(|(k, _)| k.cmp(key))
            .ok()
            .map(|i| self.entries.remove(i).1)
    }

    pub(super) fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        self.entries.retain_mut(|(key, value)| keep(key, value));
    }

    pub(super) fn lookup_or_insert(&mut self, key: K, value: V) -> Option<V>
    where
        V: Copy,
    {
        if self
            .entries
            .last()
            .is_none_or(|(last_key, _)| *last_key < key)
        {
            self.entries.push((key, value));
            return None;
        }
        match self.entries.binary_search_by(|(k, _)| k.cmp(&key)) {
            Ok(entry_index) => Some(self.entries[entry_index].1),
            Err(insert_index) => {
                self.entries.insert(insert_index, (key, value));
                None
            }
        }
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries.iter().map(|(k, v)| (k, v))
    }

    #[inline]
    pub(super) fn range_from(&self, mut before: impl FnMut(&K) -> bool) -> &[(K, V)] {
        let start_index = self.entries.partition_point(|(k, _)| before(k));
        &self.entries[start_index..]
    }

    pub(super) fn keys(&self) -> impl Iterator<Item = K> + '_
    where
        K: Copy,
    {
        self.entries.iter().map(|(k, _)| *k)
    }

    pub(super) fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.entries.iter_mut().map(|(_, v)| v)
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for FlatMap<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        let mut entries: Vec<(K, V)> = iter.into_iter().collect();
        if entries.len() > 1 && !entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            if !entries.is_sorted_by(|left, right| left.0 <= right.0) {
                entries.sort_by(|left, right| left.0.cmp(&right.0));
            }
            let mut compacted: Vec<(K, V)> = Vec::with_capacity(entries.len());
            for (key, value) in entries {
                if let Some(last) = compacted.last_mut()
                    && last.0 == key
                {
                    last.1 = value;
                } else {
                    compacted.push((key, value));
                }
            }
            entries = compacted;
        }
        Self { entries }
    }
}

impl<K: Ord, V> std::ops::Index<&K> for FlatMap<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &Self::Output {
        self.get(key).expect("missing key in FlatMap")
    }
}

#[derive(Clone)]
pub(super) struct FlatSet<K> {
    entries: Vec<K>,
}

impl<K> Default for FlatSet<K> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<K: Ord> FlatSet<K> {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(super) fn contains(&self, key: &K) -> bool {
        self.entries.binary_search(key).is_ok()
    }

    pub(super) fn insert(&mut self, key: K) -> bool {
        if self.entries.last().is_none_or(|last_key| *last_key < key) {
            self.entries.push(key);
            return true;
        }
        match self.entries.binary_search(&key) {
            Ok(_) => false,
            Err(i) => {
                self.entries.insert(i, key);
                true
            }
        }
    }

    pub(super) fn iter(&self) -> std::slice::Iter<'_, K> {
        self.entries.iter()
    }

    pub(super) fn extend<I: IntoIterator<Item = K>>(&mut self, iter: I) {
        self.entries.extend(iter);
        if self.entries.len() > 1 {
            if !self.entries.is_sorted() {
                self.entries.sort_unstable();
            }
            self.entries.dedup();
        }
    }
}

impl<K: Ord> FromIterator<K> for FlatSet<K> {
    fn from_iter<I: IntoIterator<Item = K>>(iter: I) -> Self {
        let mut entries: Vec<K> = iter.into_iter().collect();
        if entries.len() > 1 {
            if !entries.is_sorted() {
                entries.sort_unstable();
            }
            entries.dedup();
        }
        Self { entries }
    }
}

impl<K> IntoIterator for FlatSet<K> {
    type Item = K;
    type IntoIter = std::vec::IntoIter<K>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

impl<'a, K> IntoIterator for &'a FlatSet<K> {
    type Item = &'a K;
    type IntoIter = std::slice::Iter<'a, K>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.iter()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ParamDisjointScope {
    Function,
    Block(semantic_vocabulary::BlockId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct ParamPlaceInfo {
    pub(super) scope: ParamDisjointScope,
    pub(super) place: semantic_vocabulary::PlaceId,
    pub(super) is_exclusive: bool,
}

#[derive(Clone, Copy)]
pub(super) struct FlagClobberPolicy<'a> {
    pub(super) flag_units: &'a [register_model::RegisterUnitId],
    pub(super) frame_address_clobbers_flags: bool,
    pub(super) alu_clobbers_flags: bool,
}

/// Unwritten slots read from one immutable buffer shared by the function.
/// Only written slots need storage, call invalidation or forwarding.
pub(super) struct SlotBytes<'a> {
    locals: &'a FlatSet<LocalStorageSlotId>,
    sizes: &'a SlotMap<usize>,
    unknown: &'a [SymByte],
    written: SlotMap<Vec<SymByte>>,
}

impl SlotBytes<'_> {
    pub(super) fn is_empty(&self) -> bool {
        self.locals.is_empty()
    }

    pub(super) fn get(&self, slot: &LocalStorageSlotId) -> Option<&[SymByte]> {
        if let Some(bytes) = self.written.get(slot) {
            return Some(bytes);
        }
        self.locals
            .contains(slot)
            .then(|| &self.unknown[..self.sizes[slot]])
    }

    pub(super) fn get_mut(&mut self, slot: &LocalStorageSlotId) -> Option<&mut [SymByte]> {
        if !self.locals.contains(slot) {
            return None;
        }
        let bytes = self.written.entry(*slot).or_default();
        if bytes.is_empty() {
            bytes.resize(self.sizes[slot], SymByte::Unknown);
        }
        Some(bytes)
    }
}

impl std::ops::Index<&LocalStorageSlotId> for SlotBytes<'_> {
    type Output = [SymByte];

    fn index(&self, slot: &LocalStorageSlotId) -> &Self::Output {
        self.get(slot).expect("promoted local slot")
    }
}

pub(super) struct BlockCtx<'a> {
    pub(super) environment: &'a ValidatedTargetRegisterEnvironment,
    pub(super) keys: &'a SelectedConstraintKeys,
    pub(super) packed_keys: &'a PackedRegKeys,
    pub(super) vec128_class: RegisterClassId,
    pub(super) gpr64_class: RegisterClassId,
    pub(super) current_block_idx: usize,
    pub(super) local_slots: &'a FlatSet<LocalStorageSlotId>,
    pub(super) raw_read_blocks: &'a SlotMap<FlatSet<usize>>,
    pub(super) structural_edge_read_slots: &'a FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    pub(super) multi_def_vregs: &'a VregSet,
    pub(super) low8_only_vregs: &'a VregSet,
    pub(super) param_place_info: &'a VregMap<ParamPlaceInfo>,
    pub(super) vreg_use_blocks: &'a VregMap<usize>,
    pub(super) obligation_read_insts: &'a InstSet,
    pub(super) flag_units: &'a [register_model::RegisterUnitId],
    pub(super) frame_address_clobbers_flags: bool,
    pub(super) alu_clobbers_flags: bool,
    pub(super) current_flags_live: bool,
    pub(super) next_inst_id: &'a mut u32,
    pub(super) next_vreg_id: &'a mut u32,
    pub(super) added_vregs: &'a mut Vec<VirtualRegister>,
    pub(super) slot_bytes: SlotBytes<'a>,
    pub(super) pending_vec_writes: SlotMap<Vec<PendingVecWrite>>,
    pub(super) ptr_origin: VregMap<PtrOrigin>,
    pub(super) gpr_const: VregMap<u64>,
    pub(super) gpr_bytes: VregMap<[SymByte; 8]>,
    pub(super) vec_high8_zero: VregMap<bool>,
    pub(super) materialized_zero_xmm: Option<VirtualRegisterId>,
    pub(super) materialized_const_xmm: FlatMap<(u64, u64), VirtualRegisterId>,
    pub(super) materialized_const_gpr: FlatMap<u64, VirtualRegisterId>,
    pub(super) materialized_local_addr: SlotMap<VirtualRegisterId>,
    pub(super) gpr_linear_offset: VregMap<(VirtualRegisterId, u64)>,
    pub(super) gpr_scaled: VregMap<(VirtualRegisterId, u64, u64)>,
    pub(super) materialized_scaled_mul: FlatMap<(VirtualRegisterId, u64), VirtualRegisterId>,
    pub(super) materialized_indexed_base:
        FlatMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId>,
    pub(super) ext_store_info: InstMap<ExtStoreInfo>,
    pub(super) ext_load8_origin: VregMap<ExtLoad8Origin>,
    pub(super) ext_load4_origin: VregMap<ExtLoad8Origin>,
    pub(super) ext_load2_origin: VregMap<ExtLoad8Origin>,
    pub(super) ext_load_pair_vec:
        FlatMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId>,
    pub(super) ext_load_single_vec: VregMap<VirtualRegisterId>,
    pub(super) ext_load16_vec:
        FlatMap<(VirtualRegisterId, u32), (SelectedInstructionId, VirtualRegisterId)>,
    pub(super) ext_vec_store_origin: FlatMap<(VirtualRegisterId, u32), VirtualRegisterId>,
    pub(super) ext_load4_quad_vec: FlatMap<
        (
            VirtualRegisterId,
            VirtualRegisterId,
            VirtualRegisterId,
            VirtualRegisterId,
        ),
        VirtualRegisterId,
    >,
    pub(super) gpr_splat_vec: FlatMap<(VirtualRegisterId, u8, bool), VirtualRegisterId>,
    pub(super) fpr_splat_vec: VregMap<[Option<VirtualRegisterId>; 2]>,
    pub(super) bits_to_f32_origin: VregMap<VirtualRegisterId>,
    pub(super) bits_to_f64_origin: VregMap<VirtualRegisterId>,
    pub(super) gpr_to_fpr_origin: VregMap<(VirtualRegisterId, bool)>,
    pub(super) fpr_copy_origin: VregMap<VirtualRegisterId>,
    pub(super) clmul_origin: VregMap<(VirtualRegisterId, VirtualRegisterId)>,
    pub(super) bit_and_origin: VregMap<(VirtualRegisterId, VirtualRegisterId)>,
    pub(super) bit_andnot_origin: VregMap<(VirtualRegisterId, VirtualRegisterId)>,
    pub(super) folded_ext_load_groups: &'a mut Vec<FoldedExtLoadGroup>,
    pub(super) mem_remap: &'a mut InstMap<Vec<(bool, SelectedInstructionId)>>,
    pub(super) mem_delete: &'a mut InstSet,
    pub(super) rehomed_origins: &'a mut Vec<(
        VirtualRegisterId,
        SelectedInstructionId,
        SelectedInstructionId,
        u16,
    )>,
}

pub(super) fn rehome_promoted_origins(
    virtual_registers: &mut [VirtualRegister],
    rehomed_origins: Vec<(
        VirtualRegisterId,
        SelectedInstructionId,
        SelectedInstructionId,
        u16,
    )>,
) {
    for (vreg, old_inst, new_inst, new_operand) in rehomed_origins {
        let reg = if virtual_registers
            .get(vreg.0 as usize)
            .is_some_and(|r| r.id == vreg)
        {
            Some(&mut virtual_registers[vreg.0 as usize])
        } else {
            virtual_registers.iter_mut().find(|r| r.id == vreg)
        };
        if let Some(reg) = reg {
            match &mut reg.origin {
                VirtualRegisterOrigin::InstructionResult { instruction, .. }
                | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
                | VirtualRegisterOrigin::AbiTransport { instruction, .. }
                    if *instruction == old_inst =>
                {
                    *instruction = new_inst;
                }
                VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } if *instruction == old_inst => {
                    *instruction = new_inst;
                    *operand = new_operand;
                }
                VirtualRegisterOrigin::InstructionResult { .. }
                | VirtualRegisterOrigin::StructuralObservation { .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::AbiTransport { .. }
                | VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::BlockParameter { .. } => {}
            }
        }
    }
}

#[derive(Clone)]
pub(super) struct SavedBlockCtxState {
    pub(super) slot_bytes: SlotMap<Vec<SymByte>>,
    pub(super) pending_vec_writes: SlotMap<Vec<PendingVecWrite>>,
    pub(super) ptr_origin: VregMap<PtrOrigin>,
    pub(super) gpr_const: VregMap<u64>,
    pub(super) gpr_bytes: VregMap<[SymByte; 8]>,
    pub(super) vec_high8_zero: VregMap<bool>,
    pub(super) materialized_zero_xmm: Option<VirtualRegisterId>,
    pub(super) materialized_const_xmm: FlatMap<(u64, u64), VirtualRegisterId>,
    pub(super) materialized_const_gpr: FlatMap<u64, VirtualRegisterId>,
    pub(super) materialized_local_addr: SlotMap<VirtualRegisterId>,
    pub(super) gpr_linear_offset: VregMap<(VirtualRegisterId, u64)>,
    pub(super) gpr_scaled: VregMap<(VirtualRegisterId, u64, u64)>,
    pub(super) materialized_scaled_mul: FlatMap<(VirtualRegisterId, u64), VirtualRegisterId>,
    pub(super) materialized_indexed_base:
        FlatMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId>,
    pub(super) ext_store_info: InstMap<ExtStoreInfo>,
    pub(super) ext_load8_origin: VregMap<ExtLoad8Origin>,
    pub(super) ext_load4_origin: VregMap<ExtLoad8Origin>,
    pub(super) ext_load2_origin: VregMap<ExtLoad8Origin>,
    pub(super) ext_load_pair_vec:
        FlatMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId>,
    pub(super) ext_load_single_vec: VregMap<VirtualRegisterId>,
    pub(super) ext_load16_vec:
        FlatMap<(VirtualRegisterId, u32), (SelectedInstructionId, VirtualRegisterId)>,
    pub(super) ext_vec_store_origin: FlatMap<(VirtualRegisterId, u32), VirtualRegisterId>,
    pub(super) ext_load4_quad_vec: FlatMap<
        (
            VirtualRegisterId,
            VirtualRegisterId,
            VirtualRegisterId,
            VirtualRegisterId,
        ),
        VirtualRegisterId,
    >,
    pub(super) gpr_splat_vec: FlatMap<(VirtualRegisterId, u8, bool), VirtualRegisterId>,
    pub(super) fpr_splat_vec: VregMap<[Option<VirtualRegisterId>; 2]>,
    pub(super) bits_to_f32_origin: VregMap<VirtualRegisterId>,
    pub(super) bits_to_f64_origin: VregMap<VirtualRegisterId>,
    pub(super) gpr_to_fpr_origin: VregMap<(VirtualRegisterId, bool)>,
    pub(super) fpr_copy_origin: VregMap<VirtualRegisterId>,
    pub(super) clmul_origin: VregMap<(VirtualRegisterId, VirtualRegisterId)>,
    pub(super) bit_and_origin: VregMap<(VirtualRegisterId, VirtualRegisterId)>,
    pub(super) bit_andnot_origin: VregMap<(VirtualRegisterId, VirtualRegisterId)>,
}

impl<'a> BlockCtx<'a> {
    pub(super) fn new(
        environment: &'a ValidatedTargetRegisterEnvironment,
        keys: &'a SelectedConstraintKeys,
        packed_keys: &'a PackedRegKeys,
        vec128_class: RegisterClassId,
        gpr64_class: RegisterClassId,
        current_block_idx: usize,
        local_slots: &'a FlatSet<LocalStorageSlotId>,
        slot_sizes: &'a SlotMap<usize>,
        unknown: &'a [SymByte],
        raw_read_blocks: &'a SlotMap<FlatSet<usize>>,
        structural_edge_read_slots: &'a FlatMap<usize, FlatSet<LocalStorageSlotId>>,
        multi_def_vregs: &'a VregSet,
        low8_only_vregs: &'a VregSet,
        param_place_info: &'a VregMap<ParamPlaceInfo>,
        vreg_use_blocks: &'a VregMap<usize>,
        obligation_read_insts: &'a InstSet,
        flag_policy: FlagClobberPolicy<'a>,
        next_inst_id: &'a mut u32,
        next_vreg_id: &'a mut u32,
        added_vregs: &'a mut Vec<VirtualRegister>,
        folded_ext_load_groups: &'a mut Vec<FoldedExtLoadGroup>,
        mem_remap: &'a mut InstMap<Vec<(bool, SelectedInstructionId)>>,
        mem_delete: &'a mut InstSet,
        rehomed_origins: &'a mut Vec<(
            VirtualRegisterId,
            SelectedInstructionId,
            SelectedInstructionId,
            u16,
        )>,
    ) -> Self {
        let slot_bytes = SlotBytes {
            locals: local_slots,
            sizes: slot_sizes,
            unknown,
            written: SlotMap::new(),
        };
        Self {
            environment,
            keys,
            packed_keys,
            vec128_class,
            gpr64_class,
            current_block_idx,
            local_slots,
            raw_read_blocks,
            structural_edge_read_slots,
            multi_def_vregs,
            low8_only_vregs,
            param_place_info,
            vreg_use_blocks,
            obligation_read_insts,
            flag_units: flag_policy.flag_units,
            frame_address_clobbers_flags: flag_policy.frame_address_clobbers_flags,
            alu_clobbers_flags: flag_policy.alu_clobbers_flags,
            current_flags_live: false,
            next_inst_id,
            next_vreg_id,
            added_vregs,
            slot_bytes,
            pending_vec_writes: SlotMap::new(),
            ptr_origin: VregMap::new(),
            gpr_const: VregMap::new(),
            gpr_bytes: VregMap::new(),
            vec_high8_zero: VregMap::new(),
            materialized_zero_xmm: None,
            materialized_const_xmm: FlatMap::new(),
            materialized_const_gpr: FlatMap::new(),
            materialized_local_addr: SlotMap::new(),
            gpr_linear_offset: VregMap::new(),
            gpr_scaled: VregMap::new(),
            materialized_scaled_mul: FlatMap::new(),
            materialized_indexed_base: FlatMap::new(),
            ext_store_info: InstMap::new(),
            ext_load8_origin: VregMap::new(),
            ext_load4_origin: VregMap::new(),
            ext_load2_origin: VregMap::new(),
            ext_load_pair_vec: FlatMap::new(),
            ext_load_single_vec: VregMap::new(),
            ext_load16_vec: FlatMap::new(),
            ext_vec_store_origin: FlatMap::new(),
            ext_load4_quad_vec: FlatMap::new(),
            gpr_splat_vec: FlatMap::new(),
            fpr_splat_vec: VregMap::new(),
            bits_to_f32_origin: VregMap::new(),
            bits_to_f64_origin: VregMap::new(),
            gpr_to_fpr_origin: VregMap::new(),
            fpr_copy_origin: VregMap::new(),
            clmul_origin: VregMap::new(),
            bit_and_origin: VregMap::new(),
            bit_andnot_origin: VregMap::new(),
            folded_ext_load_groups,
            mem_remap,
            mem_delete,
            rehomed_origins,
        }
    }

    pub(super) fn save_state(&mut self) -> SavedBlockCtxState {
        SavedBlockCtxState {
            slot_bytes: std::mem::take(&mut self.slot_bytes.written),
            pending_vec_writes: self.pending_vec_writes.clone(),
            ptr_origin: self.ptr_origin.clone(),
            gpr_const: self.gpr_const.clone(),
            gpr_bytes: self.gpr_bytes.clone(),
            vec_high8_zero: self.vec_high8_zero.clone(),
            materialized_zero_xmm: self.materialized_zero_xmm,
            materialized_const_xmm: self.materialized_const_xmm.clone(),
            materialized_const_gpr: self.materialized_const_gpr.clone(),
            materialized_local_addr: self.materialized_local_addr.clone(),
            gpr_linear_offset: self.gpr_linear_offset.clone(),
            gpr_scaled: self.gpr_scaled.clone(),
            materialized_scaled_mul: self.materialized_scaled_mul.clone(),
            materialized_indexed_base: self.materialized_indexed_base.clone(),
            ext_store_info: self.ext_store_info.clone(),
            ext_load8_origin: self.ext_load8_origin.clone(),
            ext_load4_origin: self.ext_load4_origin.clone(),
            ext_load2_origin: self.ext_load2_origin.clone(),
            ext_load_pair_vec: self.ext_load_pair_vec.clone(),
            ext_load_single_vec: self.ext_load_single_vec.clone(),
            ext_load16_vec: self.ext_load16_vec.clone(),
            ext_vec_store_origin: self.ext_vec_store_origin.clone(),
            ext_load4_quad_vec: self.ext_load4_quad_vec.clone(),
            gpr_splat_vec: self.gpr_splat_vec.clone(),
            fpr_splat_vec: self.fpr_splat_vec.clone(),
            bits_to_f32_origin: self.bits_to_f32_origin.clone(),
            bits_to_f64_origin: self.bits_to_f64_origin.clone(),
            gpr_to_fpr_origin: self.gpr_to_fpr_origin.clone(),
            fpr_copy_origin: self.fpr_copy_origin.clone(),
            clmul_origin: self.clmul_origin.clone(),
            bit_and_origin: self.bit_and_origin.clone(),
            bit_andnot_origin: self.bit_andnot_origin.clone(),
        }
    }

    pub(super) fn restore_state(&mut self, state: SavedBlockCtxState) {
        self.slot_bytes.written = state.slot_bytes;
        self.pending_vec_writes = state.pending_vec_writes;
        self.ptr_origin = state.ptr_origin;
        self.gpr_const = state.gpr_const;
        self.gpr_bytes = state.gpr_bytes;
        self.vec_high8_zero = state.vec_high8_zero;
        self.materialized_zero_xmm = state.materialized_zero_xmm;
        self.materialized_const_xmm = state.materialized_const_xmm;
        self.materialized_const_gpr = state.materialized_const_gpr;
        self.materialized_local_addr = state.materialized_local_addr;
        self.gpr_linear_offset = state.gpr_linear_offset;
        self.gpr_scaled = state.gpr_scaled;
        self.materialized_scaled_mul = state.materialized_scaled_mul;
        self.materialized_indexed_base = state.materialized_indexed_base;
        self.ext_store_info = state.ext_store_info;
        self.ext_load8_origin = state.ext_load8_origin;
        self.ext_load4_origin = state.ext_load4_origin;
        self.ext_load2_origin = state.ext_load2_origin;
        self.ext_load_pair_vec = state.ext_load_pair_vec;
        self.ext_load_single_vec = state.ext_load_single_vec;
        self.ext_load16_vec = state.ext_load16_vec;
        self.ext_vec_store_origin = state.ext_vec_store_origin;
        self.ext_load4_quad_vec = state.ext_load4_quad_vec;
        self.gpr_splat_vec = state.gpr_splat_vec;
        self.fpr_splat_vec = state.fpr_splat_vec;
        self.bits_to_f32_origin = state.bits_to_f32_origin;
        self.bits_to_f64_origin = state.bits_to_f64_origin;
        self.gpr_to_fpr_origin = state.gpr_to_fpr_origin;
        self.fpr_copy_origin = state.fpr_copy_origin;
        self.clmul_origin = state.clmul_origin;
        self.bit_and_origin = state.bit_and_origin;
        self.bit_andnot_origin = state.bit_andnot_origin;
    }

    pub(super) fn maybe_complete_local_vec_chunk(
        &mut self,
        slot: LocalStorageSlotId,
        write_off: u32,
        write_len: u32,
    ) {
        let Some(bytes) = self.slot_bytes.get(&slot) else {
            return;
        };
        let start_chunk = (write_off / 16) * 16;
        let end_off = write_off.saturating_add(write_len);
        let mut chunk = start_chunk;
        while chunk < end_off && (chunk as usize) + 16 <= bytes.len() {
            if let Some(v) = match_vec_lanes(&bytes[(chunk as usize)..(chunk as usize + 16)], 0) {
                let entries = self.pending_vec_writes.entry(slot).or_default();
                let already = entries
                    .iter()
                    .any(|e| e.offset == chunk && e.len == 16 && e.vreg == v);
                if !already {
                    entries.retain(|e| {
                        let e_end = e.offset.saturating_add(e.len);
                        !(chunk <= e.offset && e_end <= chunk + 16)
                    });
                    entries.push(PendingVecWrite {
                        offset: chunk,
                        len: 16,
                        vreg: v,
                        is_gpr: false,
                    });
                }
            }
            chunk += 16;
        }
    }

    pub(super) fn invalidate_ext_loads_only(&mut self) {
        self.ext_load8_origin.clear();
        self.ext_load4_origin.clear();
        self.ext_load2_origin.clear();
        self.ext_load_pair_vec.clear();
        self.ext_load_single_vec.clear();
        self.ext_load16_vec.clear();
        self.ext_load4_quad_vec.clear();
    }

    pub(super) fn invalidate_ext_loads(&mut self) {
        self.invalidate_ext_loads_only();
        self.ext_vec_store_origin.clear();
    }

    pub(super) fn ext_bases_disjoint(
        &self,
        first_base: VirtualRegisterId,
        second_base: VirtualRegisterId,
    ) -> bool {
        if first_base == second_base {
            return false;
        }
        let (Some(&first_info), Some(&second_info)) = (
            self.param_place_info.get(&first_base),
            self.param_place_info.get(&second_base),
        ) else {
            return false;
        };
        first_info.scope == second_info.scope
            && first_info.place != second_info.place
            && (first_info.is_exclusive || second_info.is_exclusive)
    }

    pub(super) fn invalidate_ext_vec_stores_for_write(
        &mut self,
        write_base: VirtualRegisterId,
        write_offset: u32,
        write_width: u32,
    ) {
        if self.ext_vec_store_origin.is_empty() {
            return;
        }
        let write_end = u64::from(write_offset) + u64::from(write_width);
        let mut surviving = FlatMap::new();
        for (&(entry_base, entry_offset), &stored_vec) in self.ext_vec_store_origin.iter() {
            let keep = if entry_base == write_base {
                let entry_end = u64::from(entry_offset) + 16;
                u64::from(entry_offset) >= write_end || u64::from(write_offset) >= entry_end
            } else {
                self.ext_bases_disjoint(entry_base, write_base)
            };
            if keep {
                surviving.insert((entry_base, entry_offset), stored_vec);
            }
        }
        self.ext_vec_store_origin = surviving;
    }

    pub(super) fn alloc_vreg(
        &mut self,
        class: RegisterClassId,
        scalar_type: ScalarType,
        inst_id: SelectedInstructionId,
        operand: u16,
    ) -> VirtualRegisterId {
        let id = VirtualRegisterId(*self.next_vreg_id);
        *self.next_vreg_id += 1;
        self.added_vregs.push(VirtualRegister {
            id,
            scalar_type,
            class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_id,
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        id
    }

    pub(super) fn alloc_vec_vreg(
        &mut self,
        inst_id: SelectedInstructionId,
        operand: u16,
    ) -> VirtualRegisterId {
        self.alloc_vreg(
            self.vec128_class,
            packed_vector_scalar_type(),
            inst_id,
            operand,
        )
    }

    pub(super) fn alloc_gpr_vreg(
        &mut self,
        inst_id: SelectedInstructionId,
        operand: u16,
    ) -> VirtualRegisterId {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type");
        self.alloc_vreg(
            self.gpr64_class,
            ScalarType::Integer(u64_ty),
            inst_id,
            operand,
        )
    }

    pub(super) fn make_inst(
        &mut self,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        vregs: &[VirtualRegisterId],
        provenance: SelectedInstructionProvenance,
    ) -> Result<SelectedInstruction, StructuralRewriteError> {
        let id = SelectedInstructionId(*self.next_inst_id);
        *self.next_inst_id += 1;
        let row = constraint_row(self.environment, key)?;
        Ok(SelectedInstruction {
            id,
            kind,
            constraint: key,
            operands: make_operands(row, vregs),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance,
        })
    }

    pub(super) fn emit_def_inst(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        uses: &[VirtualRegisterId],
        is_vec_def: bool,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(SelectedInstructionId, VirtualRegisterId), StructuralRewriteError> {
        let id = SelectedInstructionId(*self.next_inst_id);
        *self.next_inst_id += 1;
        let row = constraint_row(self.environment, key)?;
        let def_idx = row
            .operands
            .iter()
            .position(|o| matches!(o.access, RegisterOperandAccess::Def))
            .ok_or(StructuralRewriteError::MissingConstraint(key))?;
        let def_vreg = if is_vec_def {
            self.alloc_vec_vreg(id, def_idx as u16)
        } else {
            self.alloc_gpr_vreg(id, def_idx as u16)
        };
        let mut vregs = Vec::with_capacity(row.operands.len());
        let mut use_iter = uses.iter().copied();
        for (idx, op) in row.operands.iter().enumerate() {
            if idx == def_idx {
                vregs.push(def_vreg);
            } else {
                let u = use_iter
                    .next()
                    .ok_or(StructuralRewriteError::MissingConstraint(key))?;
                let _ = op;
                vregs.push(u);
            }
        }
        out.push(SelectedInstruction {
            id,
            kind,
            constraint: key,
            operands: make_operands(row, &vregs),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance,
        });
        Ok((id, def_vreg))
    }

    pub(super) fn emit_multi_def_inst(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        uses: &[VirtualRegisterId],
        def_count: usize,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(SelectedInstructionId, Vec<VirtualRegisterId>), StructuralRewriteError> {
        let id = SelectedInstructionId(*self.next_inst_id);
        *self.next_inst_id += 1;
        let row = constraint_row(self.environment, key)?;
        let mut defs = Vec::with_capacity(def_count);
        let mut vregs = Vec::with_capacity(row.operands.len());
        let mut use_iter = uses.iter().copied();
        for (idx, op) in row.operands.iter().enumerate() {
            if matches!(op.access, RegisterOperandAccess::Def) {
                let def_vreg = self.alloc_vec_vreg(id, idx as u16);
                defs.push(def_vreg);
                vregs.push(def_vreg);
            } else {
                let u = use_iter
                    .next()
                    .ok_or(StructuralRewriteError::MissingConstraint(key))?;
                vregs.push(u);
            }
        }
        if defs.len() != def_count || use_iter.next().is_some() {
            return Err(StructuralRewriteError::MissingConstraint(key));
        }
        out.push(SelectedInstruction {
            id,
            kind,
            constraint: key,
            operands: make_operands(row, &vregs),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance,
        });
        Ok((id, defs))
    }

    pub(super) fn local_addr_vreg(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        if let Some(&addr) = self.materialized_local_addr.get(&slot) {
            return Ok(addr);
        }
        let key = self
            .keys
            .frame_address
            .ok_or_else(StructuralRewriteError::custody)?;
        let insert_idx = if self.frame_address_clobbers_flags && self.current_flags_live {
            let touches_flags = |units: &[register_model::RegisterUnitId]| {
                units.iter().any(|u| self.flag_units.contains(u))
            };
            out.iter()
                .rposition(|inst| {
                    (touches_flags(&inst.implicit_defs) || touches_flags(&inst.clobbers))
                        && !touches_flags(&inst.implicit_uses)
                })
                .unwrap_or(0)
        } else {
            out.len()
        };
        let (_, addr) = self.emit_def_inst(
            out,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            key,
            &[],
            false,
            SelectedInstructionProvenance::default(),
        )?;
        if insert_idx < out.len() - 1 {
            let frame_addr_inst = out.pop().expect("just pushed FrameAddress");
            out.insert(insert_idx, frame_addr_inst);
        }
        self.materialized_local_addr.insert(slot, addr);
        self.ptr_origin
            .insert(addr, PtrOrigin::Local { slot, offset: 0 });
        Ok(addr)
    }

    pub(super) fn local_addr_at_offset(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
        offset: u32,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        let base = self.local_addr_vreg(out, slot)?;
        if offset == 0 {
            return Ok(base);
        }
        let key = self
            .keys
            .address_offset
            .ok_or_else(StructuralRewriteError::custody)?;
        let (_, ptr) = self.emit_def_inst(
            out,
            SelectedInstructionKind::AddressOffset {
                byte_offset: offset,
            },
            key,
            &[base],
            false,
            SelectedInstructionProvenance::default(),
        )?;
        self.ptr_origin
            .insert(ptr, PtrOrigin::Local { slot, offset });
        Ok(ptr)
    }

    pub(super) fn ext_addr_at_offset(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        base: VirtualRegisterId,
        offset: u32,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        if offset == 0 {
            return Ok(base);
        }
        let key = self
            .keys
            .address_offset
            .ok_or_else(StructuralRewriteError::custody)?;
        let (_, ptr) = self.emit_def_inst(
            out,
            SelectedInstructionKind::AddressOffset {
                byte_offset: offset,
            },
            key,
            &[base],
            false,
            SelectedInstructionProvenance::default(),
        )?;
        self.ptr_origin
            .insert(ptr, PtrOrigin::External { base, offset });
        Ok(ptr)
    }

    pub(super) fn flush_all_pending(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
    ) -> Result<(), StructuralRewriteError> {
        let slots: Vec<LocalStorageSlotId> = self.pending_vec_writes.keys().collect();
        for slot in slots {
            let size = self.slot_bytes.get(&slot).map_or(0, <[SymByte]>::len) as u32;
            self.flush_pending_overlap(out, slot, 0, size, false)?;
        }
        Ok(())
    }

    pub(super) fn clear_call_clobbered_state(&mut self) {
        self.invalidate_ext_loads();
        self.materialized_zero_xmm = None;
        self.materialized_const_xmm.clear();
        self.materialized_const_gpr.clear();
        self.gpr_splat_vec.clear();
        self.fpr_splat_vec.clear();
        self.gpr_to_fpr_origin.clear();
        self.fpr_copy_origin.clear();
        self.bits_to_f32_origin.clear();
        self.bits_to_f64_origin.clear();
        self.materialized_local_addr.clear();
        self.clmul_origin.clear();
        self.bit_and_origin.clear();
        self.bit_andnot_origin.clear();
        self.gpr_bytes.retain(|_, bytes| {
            !bytes
                .iter()
                .any(|b| matches!(b, SymByte::VecLaneByte { .. }))
        });
        for bytes in self.slot_bytes.written.values_mut() {
            for b in bytes.iter_mut() {
                if !matches!(b, SymByte::Const(_)) {
                    *b = SymByte::Unknown;
                }
            }
        }
    }

    pub(super) fn resolve_ptr(&self, vreg: VirtualRegisterId) -> Option<PtrOrigin> {
        if let Some(&orig) = self.ptr_origin.get(&vreg) {
            return Some(orig);
        }
        if !self.multi_def_vregs.contains(&vreg) {
            return Some(PtrOrigin::External {
                base: vreg,
                offset: 0,
            });
        }
        None
    }

    pub(super) fn gpr_bytes_or_symbolic(&self, vreg: VirtualRegisterId) -> [SymByte; 8] {
        if let Some(&bytes) = self.gpr_bytes.get(&vreg) {
            return bytes;
        }
        if !self.multi_def_vregs.contains(&vreg) {
            return std::array::from_fn(|i| SymByte::GprByte {
                vreg,
                byte_index: i as u8,
            });
        }
        [SymByte::Unknown; 8]
    }

    /// Ensure `(base, offset)` is directly encodable for a `width`-byte packed
    /// memory operation on the target architecture, emitting `AddressOffset`
    /// when the offset exceeds the target's immediate addressing form.
    pub(super) fn prepare_packed_mem_addr(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        base: VirtualRegisterId,
        offset: u32,
        width: u32,
    ) -> Result<(VirtualRegisterId, u32), StructuralRewriteError> {
        if packed_mem_offset_supported(
            self.environment.physical().model().architecture,
            offset,
            width,
        ) {
            return Ok((base, offset));
        }
        let Some(addr_off_key) = self.keys.address_offset else {
            return Err(StructuralRewriteError::custody());
        };
        let (_, shifted) = self.emit_def_inst(
            out,
            SelectedInstructionKind::AddressOffset {
                byte_offset: offset,
            },
            addr_off_key,
            &[base],
            false,
            SelectedInstructionProvenance::default(),
        )?;
        Ok((shifted, 0))
    }

    pub(super) fn flush_pending_overlap(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
        write_off: u32,
        write_len: u32,
        drop_fully_covered: bool,
    ) -> Result<(), StructuralRewriteError> {
        let Some(entries) = self.pending_vec_writes.get_mut(&slot) else {
            return Ok(());
        };
        let w_end = write_off.saturating_add(write_len);
        let mut to_flush = Vec::new();
        let mut kept = Vec::with_capacity(entries.len());
        for entry in entries.drain(..) {
            let e_end = entry.offset.saturating_add(entry.len);
            let overlaps = entry.offset < w_end && write_off < e_end;
            if !overlaps {
                kept.push(entry);
                continue;
            }
            let covered = drop_fully_covered && write_off <= entry.offset && e_end <= w_end;
            if !covered {
                to_flush.push(entry);
            }
        }
        *entries = kept;

        for entry in to_flush {
            let base = self.local_addr_vreg(out, slot)?;
            let (addr, store_off) =
                self.prepare_packed_mem_addr(out, base, entry.offset, entry.len)?;
            let (kind, key) = if entry.is_gpr {
                let store_key = self
                    .keys
                    .store
                    .ok_or_else(StructuralRewriteError::custody)?;
                let byte_size =
                    u8::try_from(entry.len).map_err(|_| StructuralRewriteError::custody())?;
                (
                    SelectedInstructionKind::Store {
                        byte_offset: store_off,
                        byte_size,
                    },
                    store_key,
                )
            } else {
                match entry.len {
                    16 => (
                        SelectedInstructionKind::PackedStore128 {
                            byte_offset: store_off,
                        },
                        self.packed_keys.store_128,
                    ),
                    8 => (
                        SelectedInstructionKind::PackedStore64 {
                            byte_offset: store_off,
                        },
                        self.packed_keys.store_64,
                    ),
                    4 => (
                        SelectedInstructionKind::PackedStore32 {
                            byte_offset: store_off,
                        },
                        self.packed_keys.store_32,
                    ),
                    _ => return Err(StructuralRewriteError::custody()),
                }
            };
            let inst = self.make_inst(
                kind,
                key,
                &[addr, entry.vreg],
                SelectedInstructionProvenance::default(),
            )?;
            out.push(inst);
        }
        Ok(())
    }

    pub(super) fn record_local_vec_write(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
        offset: u32,
        len: u32,
        vreg: VirtualRegisterId,
    ) -> Result<(), StructuralRewriteError> {
        self.flush_pending_overlap(out, slot, offset, len, true)?;
        let bytes = self.slot_bytes.get_mut(&slot).unwrap();
        for i in 0..(len as usize) {
            bytes[(offset as usize) + i] = SymByte::VecLaneByte {
                vreg,
                byte_index: i as u8,
            };
        }
        self.pending_vec_writes
            .entry(slot)
            .or_default()
            .push(PendingVecWrite {
                offset,
                len,
                vreg,
                is_gpr: false,
            });
        Ok(())
    }

    pub(super) fn record_local_gpr32_write(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
        offset: u32,
        vreg: VirtualRegisterId,
    ) -> Result<(), StructuralRewriteError> {
        self.flush_pending_overlap(out, slot, offset, 4, true)?;
        let bytes = self.slot_bytes.get_mut(&slot).unwrap();
        for i in 0..4usize {
            bytes[(offset as usize) + i] = SymByte::GprByte {
                vreg,
                byte_index: i as u8,
            };
        }
        self.pending_vec_writes
            .entry(slot)
            .or_default()
            .push(PendingVecWrite {
                offset,
                len: 4,
                vreg,
                is_gpr: true,
            });
        Ok(())
    }

    pub(super) fn get_or_materialize_zero(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        prov: Option<SelectedInstructionProvenance>,
    ) -> Result<(Option<SelectedInstructionId>, VirtualRegisterId), StructuralRewriteError> {
        if prov.as_ref().is_none_or(is_pure_provenance)
            && let Some(z) = self.materialized_zero_xmm
        {
            return Ok((None, z));
        }
        let p = prov.unwrap_or_default();
        let is_pure = is_pure_provenance(&p);
        let (id, z) = self.emit_def_inst(
            out,
            SelectedInstructionKind::PackedMaterializeZero,
            self.packed_keys.materialize_zero,
            &[],
            true,
            p,
        )?;
        self.vec_high8_zero.insert(z, true);
        if is_pure {
            self.materialized_zero_xmm = Some(z);
        }
        Ok((Some(id), z))
    }

    pub(super) fn get_or_materialize_gpr_const(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        val: u64,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        if let Some(&r) = self.materialized_const_gpr.get(&val) {
            return Ok(r);
        }
        let (_, r) = self.emit_def_inst(
            out,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(u128::from(val)),
            },
            self.keys.materialize_i64,
            &[],
            false,
            SelectedInstructionProvenance::default(),
        )?;
        self.materialized_const_gpr.insert(val, r);
        self.gpr_const.insert(r, val);
        self.gpr_bytes.insert(r, const_bytes_u64(val));
        Ok(r)
    }

    pub(super) fn get_or_materialize_vec_const(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        lo: u64,
        hi: u64,
        prov: Option<SelectedInstructionProvenance>,
    ) -> Result<(Option<SelectedInstructionId>, VirtualRegisterId), StructuralRewriteError> {
        if lo == 0 && hi == 0 {
            return self.get_or_materialize_zero(out, prov);
        }
        if prov.as_ref().is_none_or(is_pure_provenance)
            && let Some(&v) = self.materialized_const_xmm.get(&(lo, hi))
        {
            return Ok((None, v));
        }
        let p = prov.unwrap_or_default();
        let is_pure = is_pure_provenance(&p);
        let (id, v) = if hi == 0 {
            let g_lo = self.get_or_materialize_gpr_const(out, lo)?;
            let (id, v) = self.emit_def_inst(
                out,
                SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                self.packed_keys.from_gpr64_zero_extend,
                &[g_lo],
                true,
                p,
            )?;
            self.vec_high8_zero.insert(v, true);
            (id, v)
        } else {
            let g_lo = self.get_or_materialize_gpr_const(out, lo)?;
            let g_hi = self.get_or_materialize_gpr_const(out, hi)?;
            let (id, v) = self.emit_def_inst(
                out,
                SelectedInstructionKind::PackedFromGpr64Pair,
                self.packed_keys.from_gpr64_pair,
                &[g_lo, g_hi],
                true,
                p,
            )?;
            self.vec_high8_zero.insert(v, false);
            (id, v)
        };
        if is_pure {
            self.materialized_const_xmm.insert((lo, hi), v);
        }
        Ok((Some(id), v))
    }

    /// Resolve an N-byte (`4`, `8`, or `16`) packed input operand into a `VECTOR128` register.
    /// Returns `(optional_read_inst_id_for_mem_access, vreg)`.
    pub(super) fn resolve_packed_input(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        ptr_vreg: VirtualRegisterId,
        width: u32,
        need_zero_ext_to_16: bool,
        prov_for_only_op: Option<SelectedInstructionProvenance>,
    ) -> Result<(Option<SelectedInstructionId>, VirtualRegisterId), StructuralRewriteError> {
        let Some(ptr) = self.resolve_ptr(ptr_vreg) else {
            return Err(StructuralRewriteError::custody());
        };
        match ptr {
            PtrOrigin::External { base, offset } => {
                if width == 16
                    && prov_for_only_op.is_none()
                    && !self.multi_def_vregs.contains(&base)
                    && let Some(&(prev_id, prev_vreg)) = self.ext_load16_vec.get(&(base, offset))
                {
                    return Ok((Some(prev_id), prev_vreg));
                }
                let raw_base = base;
                let raw_offset = offset;
                let (base, offset) = self.prepare_packed_mem_addr(out, base, offset, width)?;
                let (kind, key, high_zero) = match width {
                    16 => (
                        SelectedInstructionKind::PackedLoad128 {
                            byte_offset: offset,
                        },
                        self.packed_keys.load_128,
                        false,
                    ),
                    8 => (
                        SelectedInstructionKind::PackedLoad64ZeroExtend {
                            byte_offset: offset,
                        },
                        self.packed_keys.load_64,
                        true,
                    ),
                    4 => (
                        SelectedInstructionKind::PackedLoad32ZeroExtend {
                            byte_offset: offset,
                        },
                        self.packed_keys.load_32,
                        true,
                    ),
                    _ => return Err(StructuralRewriteError::custody()),
                };
                let (id, v) = self.emit_def_inst(
                    out,
                    kind,
                    key,
                    &[base],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(v, high_zero);
                if width == 16 && !self.multi_def_vregs.contains(&raw_base) {
                    self.ext_load16_vec.insert((raw_base, raw_offset), (id, v));
                }
                Ok((Some(id), v))
            }
            PtrOrigin::Local { slot, offset } => self.resolve_packed_local_slice(
                out,
                slot,
                offset,
                width,
                need_zero_ext_to_16,
                prov_for_only_op,
            ),
        }
    }

    pub(super) fn resolve_packed_local_slice(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
        offset: u32,
        width: u32,
        need_zero_ext_to_16: bool,
        prov_for_only_op: Option<SelectedInstructionProvenance>,
    ) -> Result<(Option<SelectedInstructionId>, VirtualRegisterId), StructuralRewriteError> {
        let p_pure = prov_for_only_op.as_ref().is_none_or(is_pure_provenance);
        let mut stack_slice = [SymByte::Unknown; 32];
        let heap_slice: Vec<SymByte>;
        let slice: &[SymByte] = {
            let src =
                &self.slot_bytes[&slot][(offset as usize)..(offset as usize + width as usize)];
            if src.len() <= stack_slice.len() {
                stack_slice[..src.len()].copy_from_slice(src);
                &stack_slice[..src.len()]
            } else {
                heap_slice = src.to_vec();
                &heap_slice
            }
        };

        // 1. All constant bytes -> zero or GPR constant materialization.
        if let Some((lo, hi)) = extract_const_pair(slice) {
            let (id_opt, v) =
                self.get_or_materialize_vec_const(out, lo, hi, prov_for_only_op.clone())?;
            return Ok((id_opt, v));
        }

        // 2. Exact full or low VecLaneByte match.
        if let Some(v) = match_vec_lanes(slice, 0) {
            let high_ok = !need_zero_ext_to_16
                || width == 16
                || (width == 8 && self.vec_high8_zero.get(&v).copied().unwrap_or(false));
            if high_ok && p_pure {
                return Ok((None, v));
            }
            if width == 8
                && need_zero_ext_to_16
                && let Some(concat_key) = self.packed_keys.concat_u8x8_reg
            {
                let (_, zero_vec) = self.get_or_materialize_zero(out, None)?;
                let (inst_id, zero_extended) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedConcatU8x8Reg,
                    concat_key,
                    &[v, zero_vec],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(zero_extended, true);
                return Ok((Some(inst_id), zero_extended));
            }
        }

        // 2-hi. High 8 bytes of a 128-bit vector (`bytes[8..16]`): shift right by 8 bytes
        //       in registers (zero-extending the upper 8 bytes) instead of flushing the
        //       16-byte vector to the local stack and reloading an 8-byte half.
        if width == 8
            && let Some(source_vec) = match_vec_lanes(slice, 8)
            && let Some(shift_right_key) = self.packed_keys.shift_right_bytes_u8x16_reg
        {
            let (inst_id, high_half) = self.emit_def_inst(
                out,
                SelectedInstructionKind::PackedShiftRightBytesU8x16Reg { count: 8 },
                shift_right_key,
                &[source_vec],
                true,
                prov_for_only_op.unwrap_or_default(),
            )?;
            self.vec_high8_zero.insert(high_half, true);
            return Ok((Some(inst_id), high_half));
        }

        // 2a. Single-FPR splat across all 16 bytes (4x f32 or 2x f64) directly from
        //     `SymByte::FprByte` (StoreFloat64Frame) or a unified `Float{32,64}ToBits`
        //     origin -> 1-insn `dup.4s`/`dup.2d` (`vpshufd 0x00`/`0x44` on x86-64) with
        //     zero GPR round-trip and zero STLF stack stores.
        if width == 16
            && let Some(shuffle_key) = self.packed_keys.shuffle_u32x4_reg
        {
            let fpr_splat = match_fpr_splat(slice).or_else(|| {
                let (g, lane_bytes) = self.match_gpr_splat(slice)?;
                let &(fpr, is_f64) = self.gpr_to_fpr_origin.get(&g)?;
                let expected_bytes = if is_f64 { 8 } else { 4 };
                (lane_bytes == expected_bytes && !self.multi_def_vregs.contains(&fpr))
                    .then_some((fpr, lane_bytes))
            });
            if let Some((fpr, lane_bytes)) = fpr_splat {
                let slot_idx = usize::from(lane_bytes == 8);
                if p_pure
                    && let Some(v) = self.fpr_splat_vec.get(&fpr).and_then(|pair| pair[slot_idx])
                {
                    return Ok((None, v));
                }
                let control = if lane_bytes == 8 { 0x44u8 } else { 0x00u8 };
                let src_vec = if let Some(f2v_key) = self.keys.float64_to_vector128 {
                    let (_, tmp) = self.emit_def_inst(
                        out,
                        SelectedInstructionKind::Float64ToVector128,
                        f2v_key,
                        &[fpr],
                        true,
                        SelectedInstructionProvenance::default(),
                    )?;
                    tmp
                } else {
                    fpr
                };
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShuffleU32x4Reg { control },
                    shuffle_key,
                    &[src_vec],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(v, false);
                if p_pure {
                    let mut pair = self
                        .fpr_splat_vec
                        .get(&fpr)
                        .copied()
                        .unwrap_or([None, None]);
                    pair[slot_idx] = Some(v);
                    self.fpr_splat_vec.insert(fpr, pair);
                }
                return Ok((Some(id), v));
            }
        }

        // 2b. Single-GPR splat across all 16 bytes (16x8, 8x16, 4x32, or 2x64) or 8 bytes
        //     (8x8, 4x16, 2x32 -> `dup.{8b,4h,2s}` on AArch64) -> single `PackedBroadcastGpr`,
        //     avoiding stack stores, STLF stalls, and shuffle masks.
        if (width == 16 || (width == 8 && !need_zero_ext_to_16))
            && let Some(broadcast_key) = self.packed_keys.broadcast_gpr
            && let Some((g, lane_bytes)) = if width == 16 {
                self.match_gpr_splat(slice)
            } else {
                self.match_gpr_splat_bytes(slice).filter(|&(_, lb)| lb < 8)
            }
        {
            let half_width = width == 8;
            if p_pure && let Some(&v) = self.gpr_splat_vec.get(&(g, lane_bytes, half_width)) {
                return Ok((None, v));
            }
            let (id, v) = self.emit_def_inst(
                out,
                SelectedInstructionKind::PackedBroadcastGpr {
                    lane_bytes,
                    half_width,
                },
                broadcast_key,
                &[g],
                true,
                prov_for_only_op.unwrap_or_default(),
            )?;
            self.vec_high8_zero.insert(
                v,
                half_width
                    && matches!(
                        self.environment.physical().model().architecture,
                        target::Architecture::Aarch64
                    ),
            );
            if p_pure {
                self.gpr_splat_vec.insert((g, lane_bytes, half_width), v);
            }
            return Ok((Some(id), v));
        }

        // 3. Exact GprByte match (only when upper bytes zero if width == 4).
        if width == 8
            && let Some(g) = match_gpr_bytes(&slice[..8])
        {
            if let Some(&orig) = self.ext_load8_origin.get(&g) {
                if p_pure && let Some(&v) = self.ext_load_single_vec.get(&g) {
                    return Ok((None, v));
                }
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedLoad64ZeroExtend {
                        byte_offset: orig.offset,
                    },
                    self.packed_keys.load_64,
                    &[orig.base],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(v, true);
                if p_pure {
                    self.ext_load_single_vec.insert(g, v);
                }
                self.folded_ext_load_groups
                    .push(FoldedExtLoadGroup::from_pair(orig.inst_id, None, id));
                return Ok((Some(id), v));
            }
            let (id, v) = self.emit_def_inst(
                out,
                SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                self.packed_keys.from_gpr64_zero_extend,
                &[g],
                true,
                prov_for_only_op.unwrap_or_default(),
            )?;
            self.vec_high8_zero.insert(v, true);
            return Ok((Some(id), v));
        }
        if width == 4
            && let Some(g) = match_gpr_bytes(&slice[..4])
            && self
                .gpr_bytes
                .get(&g)
                .is_some_and(|b| b[4..8] == [SymByte::Const(0); 4])
        {
            let (id, v) = self.emit_def_inst(
                out,
                SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                self.packed_keys.from_gpr64_zero_extend,
                &[g],
                true,
                prov_for_only_op.unwrap_or_default(),
            )?;
            self.vec_high8_zero.insert(v, true);
            return Ok((Some(id), v));
        }
        if width == 16
            && let Some(g_lo) = self.find_gpr_holding_lane(&slice[0..8])
        {
            if slice[8..16].iter().all(|b| matches!(b, SymByte::Const(0))) {
                if let Some(&orig) = self.ext_load8_origin.get(&g_lo) {
                    if p_pure && let Some(&v) = self.ext_load_single_vec.get(&g_lo) {
                        return Ok((None, v));
                    }
                    let (id, v) = self.emit_def_inst(
                        out,
                        SelectedInstructionKind::PackedLoad64ZeroExtend {
                            byte_offset: orig.offset,
                        },
                        self.packed_keys.load_64,
                        &[orig.base],
                        true,
                        prov_for_only_op.unwrap_or_default(),
                    )?;
                    self.vec_high8_zero.insert(v, true);
                    if p_pure {
                        self.ext_load_single_vec.insert(g_lo, v);
                    }
                    self.folded_ext_load_groups
                        .push(FoldedExtLoadGroup::from_pair(orig.inst_id, None, id));
                    return Ok((Some(id), v));
                }
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                    self.packed_keys.from_gpr64_zero_extend,
                    &[g_lo],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(v, true);
                return Ok((Some(id), v));
            }
            if let Some(g_hi) = self.find_gpr_holding_lane(&slice[8..16]) {
                if let (Some(&orig_lo), Some(&orig_hi)) = (
                    self.ext_load8_origin.get(&g_lo),
                    self.ext_load8_origin.get(&g_hi),
                ) && orig_lo.base == orig_hi.base
                    && orig_lo.offset.checked_add(8) == Some(orig_hi.offset)
                    && packed_mem_offset_supported(
                        self.environment.physical().model().architecture,
                        orig_lo.offset,
                        16,
                    )
                {
                    if p_pure && let Some(&v) = self.ext_load_pair_vec.get(&(g_lo, g_hi)) {
                        return Ok((None, v));
                    }
                    let (id, v) = self.emit_def_inst(
                        out,
                        SelectedInstructionKind::PackedLoad128 {
                            byte_offset: orig_lo.offset,
                        },
                        self.packed_keys.load_128,
                        &[orig_lo.base],
                        true,
                        prov_for_only_op.unwrap_or_default(),
                    )?;
                    self.vec_high8_zero.insert(v, false);
                    if p_pure {
                        self.ext_load_pair_vec.insert((g_lo, g_hi), v);
                    }
                    self.folded_ext_load_groups
                        .push(FoldedExtLoadGroup::from_pair(
                            orig_lo.inst_id,
                            Some(orig_hi.inst_id),
                            id,
                        ));
                    return Ok((Some(id), v));
                }
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedFromGpr64Pair,
                    self.packed_keys.from_gpr64_pair,
                    &[g_lo, g_hi],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(v, false);
                return Ok((Some(id), v));
            }
        }

        // 3b. Four 32-bit GPR lanes (e.g. `[f32; 4]` / `[u32; 4]` packed into a local slot):
        //     (a) 4 contiguous external Load32 -> single PackedLoad128 (zero stack stores / zero STLF)
        //     (b) General 4x32-bit GPR/const/zero-extended lanes [g0, g1, g2, g3] -> pack into
        //         two 64-bit GPRs and assemble with PackedFromGpr64Pair.
        if width == 16
            && let (Some(l0), Some(l1), Some(l2), Some(l3)) = (
                self.match_gpr32_lane(&slice[0..4]),
                self.match_gpr32_lane(&slice[4..8]),
                self.match_gpr32_lane(&slice[8..12]),
                self.match_gpr32_lane(&slice[12..16]),
            )
        {
            let arch = self.environment.physical().model().architecture;
            if let (Gpr32Lane::Reg(g0), Gpr32Lane::Reg(g1), Gpr32Lane::Reg(g2), Gpr32Lane::Reg(g3)) =
                (l0, l1, l2, l3)
                && let (Some(&o0), Some(&o1), Some(&o2), Some(&o3)) = (
                    self.ext_load4_origin.get(&g0),
                    self.ext_load4_origin.get(&g1),
                    self.ext_load4_origin.get(&g2),
                    self.ext_load4_origin.get(&g3),
                )
                && o0.base == o1.base
                && o0.base == o2.base
                && o0.base == o3.base
                && o0.offset.checked_add(4) == Some(o1.offset)
                && o0.offset.checked_add(8) == Some(o2.offset)
                && o0.offset.checked_add(12) == Some(o3.offset)
                && packed_mem_offset_supported(arch, o0.offset, 16)
            {
                if p_pure && let Some(&v) = self.ext_load4_quad_vec.get(&(g0, g1, g2, g3)) {
                    return Ok((None, v));
                }
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedLoad128 {
                        byte_offset: o0.offset,
                    },
                    self.packed_keys.load_128,
                    &[o0.base],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(v, false);
                if p_pure {
                    self.ext_load4_quad_vec.insert((g0, g1, g2, g3), v);
                }
                self.folded_ext_load_groups
                    .push(FoldedExtLoadGroup::from_quad(
                        [o0.inst_id, o1.inst_id, o2.inst_id, o3.inst_id],
                        id,
                    ));
                return Ok((Some(id), v));
            }
            // (b) General 4x32-bit GPR/const/zero-extended lanes [l0, l1, l2, l3] -> pack
            //     into two 64-bit GPRs and assemble with PackedFromGpr64Pair (fmov d, lo;
            //     ins v.d[1], hi on AArch64; movq + pinsrq on x86-64). Avoids 4x str w +
            //     ldr q partial store-forwarding stalls; skips ZeroExtendU32 when the low
            //     lane is already known upper-32-bit zero.
            //     Skip when condition flags are live and shift/or ALU ops clobber flags.
            if !(self.current_flags_live && self.alu_clobbers_flags) {
                let lo = self.pack_gpr32_pair(out, l0, l1)?;
                let hi = self.pack_gpr32_pair(out, l2, l3)?;
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedFromGpr64Pair,
                    self.packed_keys.from_gpr64_pair,
                    &[lo, hi],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(v, false);
                return Ok((Some(id), v));
            }
        }

        // 3c. Four contiguous external 16-bit loads in the low 8 bytes + 8 zero bytes
        //     (e.g. `u16x8::load_low4` / `[src[0], src[1], src[2], src[3], 0, 0, 0, 0]`):
        //     coalesce directly into a single 8-byte `PackedLoad64ZeroExtend` (`ldr d` / `vmovq`)
        //     with zero stack stores.
        let match_gpr16_reg = |bytes: &[SymByte]| -> Option<VirtualRegisterId> {
            if let [
                SymByte::GprByte {
                    vreg: g0,
                    byte_index: 0,
                },
                SymByte::GprByte {
                    vreg: g1,
                    byte_index: 1,
                },
            ] = bytes
                && g0 == g1
            {
                Some(*g0)
            } else {
                None
            }
        };
        if width == 16
            && slice[8..16].iter().all(|b| matches!(b, SymByte::Const(0)))
            && let (Some(g0), Some(g1), Some(g2), Some(g3)) = (
                match_gpr16_reg(&slice[0..2]),
                match_gpr16_reg(&slice[2..4]),
                match_gpr16_reg(&slice[4..6]),
                match_gpr16_reg(&slice[6..8]),
            )
            && let (Some(&o0), Some(&o1), Some(&o2), Some(&o3)) = (
                self.ext_load2_origin.get(&g0),
                self.ext_load2_origin.get(&g1),
                self.ext_load2_origin.get(&g2),
                self.ext_load2_origin.get(&g3),
            )
            && o0.base == o1.base
            && o0.base == o2.base
            && o0.base == o3.base
            && o0.offset.checked_add(2) == Some(o1.offset)
            && o0.offset.checked_add(4) == Some(o2.offset)
            && o0.offset.checked_add(6) == Some(o3.offset)
            && packed_mem_offset_supported(
                self.environment.physical().model().architecture,
                o0.offset,
                8,
            )
        {
            if p_pure && let Some(&v) = self.ext_load4_quad_vec.get(&(g0, g1, g2, g3)) {
                return Ok((None, v));
            }
            let (id, v) = self.emit_def_inst(
                out,
                SelectedInstructionKind::PackedLoad64ZeroExtend {
                    byte_offset: o0.offset,
                },
                self.packed_keys.load_64,
                &[o0.base],
                true,
                prov_for_only_op.unwrap_or_default(),
            )?;
            self.vec_high8_zero.insert(v, true);
            if p_pure {
                self.ext_load4_quad_vec.insert((g0, g1, g2, g3), v);
            }
            self.folded_ext_load_groups
                .push(FoldedExtLoadGroup::from_quad(
                    [o0.inst_id, o1.inst_id, o2.inst_id, o3.inst_id],
                    id,
                ));
            return Ok((Some(id), v));
        }

        // 4. Memory load from Local(slot): flush any deferred overlapping vec writes first.
        self.flush_pending_overlap(out, slot, offset, width, false)?;
        let base = self.local_addr_vreg(out, slot)?;
        let (addr, offset) = self.prepare_packed_mem_addr(out, base, offset, width)?;
        let (kind, key, high_zero) = match width {
            16 => (
                SelectedInstructionKind::PackedLoad128 {
                    byte_offset: offset,
                },
                self.packed_keys.load_128,
                false,
            ),
            8 => (
                SelectedInstructionKind::PackedLoad64ZeroExtend {
                    byte_offset: offset,
                },
                self.packed_keys.load_64,
                true,
            ),
            4 => (
                SelectedInstructionKind::PackedLoad32ZeroExtend {
                    byte_offset: offset,
                },
                self.packed_keys.load_32,
                true,
            ),
            _ => return Err(StructuralRewriteError::custody()),
        };
        let (id, v) = self.emit_def_inst(
            out,
            kind,
            key,
            &[addr],
            true,
            prov_for_only_op.unwrap_or_default(),
        )?;
        self.vec_high8_zero.insert(v, high_zero);
        Ok((Some(id), v))
    }

    pub(super) fn max_u32_value(&self, vreg: VirtualRegisterId) -> Option<u32> {
        let bytes = self.gpr_bytes.get(&vreg)?;
        if !bytes[4..8].iter().all(|b| matches!(b, SymByte::Const(0))) {
            return None;
        }
        let max_byte = |b: SymByte| match b {
            SymByte::Const(v) => v,
            SymByte::VecLaneByte { .. }
            | SymByte::GprByte { .. }
            | SymByte::FprByte { .. }
            | SymByte::Unknown => u8::MAX,
        };
        Some(u32::from_le_bytes([
            max_byte(bytes[0]),
            max_byte(bytes[1]),
            max_byte(bytes[2]),
            max_byte(bytes[3]),
        ]))
    }

    pub(super) fn record_upper32_zero_if_u32_sum(
        &mut self,
        dst: VirtualRegisterId,
        max_lhs: u32,
        max_rhs: u64,
    ) {
        if u64::from(max_lhs)
            .checked_add(max_rhs)
            .is_some_and(|sum| sum <= u64::from(u32::MAX))
        {
            self.gpr_bytes.insert(
                dst,
                [
                    SymByte::GprByte {
                        vreg: dst,
                        byte_index: 0,
                    },
                    SymByte::GprByte {
                        vreg: dst,
                        byte_index: 1,
                    },
                    SymByte::GprByte {
                        vreg: dst,
                        byte_index: 2,
                    },
                    SymByte::GprByte {
                        vreg: dst,
                        byte_index: 3,
                    },
                    SymByte::Const(0),
                    SymByte::Const(0),
                    SymByte::Const(0),
                    SymByte::Const(0),
                ],
            );
        }
    }

    fn is_upper32_zero(&self, vreg: VirtualRegisterId) -> bool {
        self.gpr_bytes
            .get(&vreg)
            .is_some_and(|bytes| bytes[4..8].iter().all(|b| matches!(b, SymByte::Const(0))))
    }

    fn match_gpr32_lane(&self, lane: &[SymByte]) -> Option<Gpr32Lane> {
        if lane.len() != 4 || lane.iter().any(|b| matches!(b, SymByte::Unknown)) {
            return None;
        }
        if let Some(vreg) = match_gpr_bytes(lane) {
            return Some(Gpr32Lane::Reg(vreg));
        }
        if let [
            SymByte::Const(b0),
            SymByte::Const(b1),
            SymByte::Const(b2),
            SymByte::Const(b3),
        ] = *lane
        {
            return Some(Gpr32Lane::Const(u32::from_le_bytes([b0, b1, b2, b3])));
        }
        // Any single-def GPR in the current block whose low 4 bytes match
        // `lane` (e.g. ZeroExtendU8/ZeroExtendU16, masked values, or shifted
        // words) can supply the lane directly without spilling through stack.
        // Because `lane` contains no `SymByte::Unknown` bytes (checked above),
        // byte-wise equality cannot spuriously match unknown GPR bytes.
        // Prefer an already-upper-32-zero register over a later packed pair
        // (such as `lo | (hi << 32)`) whose low 4 bytes also match `lane`, so
        // `pack_gpr32_pair` avoids emitting a redundant `ZeroExtendU32` and
        // lets DCE remove any superseded pack instruction.
        self.gpr_bytes
            .iter()
            .filter(|&(vreg, bytes)| !self.multi_def_vregs.contains(&vreg) && &bytes[0..4] == lane)
            .map(|(vreg, _)| vreg)
            .max_by_key(|&vreg| (self.is_upper32_zero(vreg), vreg.0))
            .map(Gpr32Lane::Reg)
    }

    fn pack_gpr32_pair(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        lo_lane: Gpr32Lane,
        hi_lane: Gpr32Lane,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        if let (Gpr32Lane::Const(c0), Gpr32Lane::Const(c1)) = (lo_lane, hi_lane) {
            return self.get_or_materialize_gpr_const(out, u64::from(c0) | (u64::from(c1) << 32));
        }
        let lo_clean = match lo_lane {
            Gpr32Lane::Const(0) => None,
            Gpr32Lane::Const(c) => Some(self.get_or_materialize_gpr_const(out, u64::from(c))?),
            Gpr32Lane::Reg(g) if self.is_upper32_zero(g) => Some(g),
            Gpr32Lane::Reg(g) => {
                let (_, ext) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::ZeroExtendU32,
                    self.keys.copy_i64,
                    &[g],
                    false,
                    SelectedInstructionProvenance::default(),
                )?;
                Some(ext)
            }
        };
        let hi_shifted = match hi_lane {
            Gpr32Lane::Const(0) => None,
            Gpr32Lane::Const(c) => {
                Some(self.get_or_materialize_gpr_const(out, u64::from(c) << 32)?)
            }
            Gpr32Lane::Reg(g) => {
                let (_, shifted) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift: 32 },
                    self.keys.extend_integer_word,
                    &[g],
                    false,
                    SelectedInstructionProvenance::default(),
                )?;
                Some(shifted)
            }
        };
        match (lo_clean, hi_shifted) {
            (Some(lo), Some(hi)) => {
                let (_, packed) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::BitwiseOrI64,
                    self.keys.subtract_i64,
                    &[lo, hi],
                    false,
                    SelectedInstructionProvenance::default(),
                )?;
                Ok(packed)
            }
            (Some(lo), None) => Ok(lo),
            (None, Some(hi)) => Ok(hi),
            (None, None) => self.get_or_materialize_gpr_const(out, 0),
        }
    }
}

#[derive(Clone, Copy)]
enum Gpr32Lane {
    Reg(VirtualRegisterId),
    Const(u32),
}

/// Match a contiguous slice of bytes originating from a single FPR (`byte_index == 0..len`).
fn match_fpr_bytes(slice: &[SymByte]) -> Option<VirtualRegisterId> {
    let SymByte::FprByte {
        vreg,
        byte_index: 0,
    } = slice.first().copied()?
    else {
        return None;
    };
    for (i, b) in slice.iter().enumerate() {
        let SymByte::FprByte {
            vreg: v,
            byte_index,
        } = *b
        else {
            return None;
        };
        if v != vreg || usize::from(byte_index) != i {
            return None;
        }
    }
    Some(vreg)
}

/// Match a 16-byte slice that repeats the low `4` or `8` bytes of a single FPR
/// across all lanes (`[f32; 4]` or `[f64; 2]`).
fn match_fpr_splat(slice: &[SymByte]) -> Option<(VirtualRegisterId, u8)> {
    if slice.len() != 16 {
        return None;
    }
    for lane_bytes in [4usize, 8] {
        if let Some(f) = match_fpr_bytes(&slice[..lane_bytes])
            && slice
                .chunks_exact(lane_bytes)
                .skip(1)
                .all(|chunk| match_fpr_bytes(chunk) == Some(f))
        {
            return Some((f, lane_bytes as u8));
        }
    }
    None
}

impl BlockCtx<'_> {
    /// Resolve a lane's symbolic bytes to a live single-def GPR holding those exact
    /// low bytes: either directly (`GprByte(g, 0..k)`) or via a tracked GPR in
    /// `self.gpr_bytes` (e.g. a shifted or zero-extended scalar such as `(dif >> 48) as u16`).
    fn find_gpr_holding_lane(&self, lane: &[SymByte]) -> Option<VirtualRegisterId> {
        if let Some(g) = match_gpr_bytes(lane) {
            return Some(g);
        }
        if lane.is_empty()
            || lane.iter().any(|b| matches!(b, SymByte::Unknown))
            || lane.iter().all(|b| matches!(b, SymByte::Const(_)))
        {
            return None;
        }
        self.gpr_bytes
            .iter()
            .filter(|&(vreg, known)| {
                !self.multi_def_vregs.contains(&vreg) && known[..lane.len()] == *lane
            })
            .map(|(vreg, _)| vreg)
            .min_by_key(|v| v.0)
    }

    /// Match a 16-byte slice that repeats the low `1`, `2`, `4`, or `8` bytes of a
    /// single GPR across all lanes (`[x; 16]`, `[x; 8]`, `[x; 4]`, `[x; 2]`).
    pub(super) fn match_gpr_splat(&self, slice: &[SymByte]) -> Option<(VirtualRegisterId, u8)> {
        if slice.len() != 16 {
            return None;
        }
        for lane_bytes in [1usize, 2, 4, 8] {
            let lane = &slice[..lane_bytes];
            if slice
                .chunks_exact(lane_bytes)
                .skip(1)
                .all(|chunk| chunk == lane)
                && let Some(g) = self.find_gpr_holding_lane(lane)
            {
                return Some((g, lane_bytes as u8));
            }
        }
        None
    }

    /// Match a 4- or 8-byte slice that repeats the low `1`, `2`, `4`, or `8` bytes of a
    /// single GPR across all lanes (one 32- or 64-bit piece of a splat).
    pub(super) fn match_gpr_splat_bytes(
        &self,
        slice: &[SymByte],
    ) -> Option<(VirtualRegisterId, u8)> {
        if slice.len() != 4 && slice.len() != 8 {
            return None;
        }
        for lane_bytes in [1usize, 2, 4, 8] {
            if lane_bytes > slice.len() {
                continue;
            }
            let lane = &slice[..lane_bytes];
            if slice
                .chunks_exact(lane_bytes)
                .skip(1)
                .all(|chunk| chunk == lane)
                && let Some(g) = self.find_gpr_holding_lane(lane)
            {
                return Some((g, lane_bytes as u8));
            }
        }
        None
    }
}

#[cfg(test)]
mod bitset_tests {
    use super::*;

    #[test]
    fn vreg_set_and_inst_set_pack_bits_across_word_boundaries() {
        let sample_ids = [0u32, 63, 64, 127, 128, 300];
        let mut vreg_set = VregSet::new();
        for &raw_id in &sample_ids {
            let vreg = VirtualRegisterId(raw_id);
            assert!(!vreg_set.contains(&vreg));
            assert!(vreg_set.insert(vreg));
            assert!(vreg_set.contains(&vreg));
            assert!(!vreg_set.insert(vreg));
        }
        assert!(!vreg_set.contains(&VirtualRegisterId(1)));
        assert!(!vreg_set.contains(&VirtualRegisterId(65)));
        assert!(!vreg_set.contains(&VirtualRegisterId(512)));
        let collected: Vec<u32> = vreg_set.into_iter().map(|vreg| vreg.0).collect();
        assert_eq!(collected, sample_ids);

        let mut inst_set = InstSet::new();
        for &raw_id in &sample_ids {
            let inst = SelectedInstructionId(raw_id);
            assert!(!inst_set.contains(&inst));
            assert!(inst_set.insert(inst));
            assert!(inst_set.contains(&inst));
            assert!(!inst_set.insert(inst));
        }
        inst_set.extend([SelectedInstructionId(64), SelectedInstructionId(301)]);
        assert!(inst_set.contains(&SelectedInstructionId(301)));
        assert!(!inst_set.contains(&SelectedInstructionId(302)));
    }
}

#[cfg(test)]
mod slot_tests {
    use super::*;

    #[test]
    fn unknown_bytes_are_shared_until_written_and_only_local_slots_are_visible() {
        let slot = |slot_index| LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index,
        };
        let mut locals = FlatSet::new();
        locals.insert(slot(0));
        locals.insert(slot(1));
        let sizes = [(slot(0), 8), (slot(1), 16), (slot(2), 32)]
            .into_iter()
            .collect();
        let mut bytes = SlotBytes {
            locals: &locals,
            sizes: &sizes,
            unknown: &[SymByte::Unknown; 16],
            written: SlotMap::new(),
        };
        assert_eq!(bytes[&slot(0)].len(), 8);
        assert!(bytes.get_mut(&slot(2)).is_none());
        assert!(bytes.written.is_empty());
        bytes.get_mut(&slot(0)).unwrap()[3] = SymByte::Const(42);
        assert!(bytes[&slot(1)] == [SymByte::Unknown; 16]);
        assert!(bytes[&slot(0)][3] == SymByte::Const(42));
    }
}
