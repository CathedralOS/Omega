// Diamond and triangle if-conversion to `SelectI64` (x86-64 `cmovcc`, AArch64 `csel`) for
// pure, non-trapping, non-memory scalar branches. We fold both SSA join-edge
// bindings and lowered shared-destination writes (requiring identical
// multi-def sets across full diamonds, or a header-defined pre-branch value
// for triangles), splice arm code before any trailing flag-setting compare,
// and rewrite single-predecessor join `BlockParameter`s so chained selections
// like `clip3` collapse into straight-line `cmp` + `csel` sequences.

pub(super) use super::flag_reuse::{
    FlagReuseScratch, fold_select_flag_reuse, fold_select_flag_reuse_with_scratch,
};
use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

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
        for (entry_key, entry_value) in iter {
            map.insert(entry_key, entry_value);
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
        for entry_key in iter {
            set.insert(entry_key);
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
    fn insert(&mut self, register: VirtualRegisterId) {
        if !self.overflow.is_empty() {
            if self.overflow.last().is_none_or(|last| *last < register) {
                self.overflow.push(register);
                return;
            }
            if let Err(insert_index) = self.overflow.binary_search(&register) {
                self.overflow.insert(insert_index, register);
            }
            return;
        }
        let len = self.inline_len as usize;
        if len == 0 || self.inline[len - 1] < register {
            if len < SMALL_VREG_INLINE_CAP {
                self.inline[len] = register;
                self.inline_len = (len + 1) as u8;
            } else {
                self.overflow.reserve(SMALL_VREG_INLINE_CAP * 2);
                self.overflow.extend_from_slice(&self.inline);
                self.overflow.push(register);
                self.inline_len = 0;
            }
            return;
        }
        let Err(insert_index) = self.inline[..len].binary_search(&register) else {
            return;
        };
        if len < SMALL_VREG_INLINE_CAP {
            self.inline.copy_within(insert_index..len, insert_index + 1);
            self.inline[insert_index] = register;
            self.inline_len = (len + 1) as u8;
        } else {
            self.overflow.reserve(SMALL_VREG_INLINE_CAP * 2);
            self.overflow
                .extend_from_slice(&self.inline[..insert_index]);
            self.overflow.push(register);
            self.overflow
                .extend_from_slice(&self.inline[insert_index..]);
            self.inline_len = 0;
        }
    }

    #[inline]
    fn contains(&self, register: &VirtualRegisterId) -> bool {
        self.as_slice().binary_search(register).is_ok()
    }

    #[inline]
    fn iter(&self) -> std::slice::Iter<'_, VirtualRegisterId> {
        self.as_slice().iter()
    }

    fn extend(&mut self, iter: impl IntoIterator<Item = VirtualRegisterId>) {
        for register in iter {
            self.insert(register);
        }
    }

    /// Returns true if every register in the symmetric difference of `self` and `other`
    /// satisfies `predicate` (zero allocations).
    fn all_symmetric_difference(
        &self,
        other: &Self,
        mut predicate: impl FnMut(VirtualRegisterId) -> bool,
    ) -> bool {
        let left_slice = self.as_slice();
        let right_slice = other.as_slice();
        let (mut left_index, mut right_index) = (0, 0);
        while left_index < left_slice.len() && right_index < right_slice.len() {
            match left_slice[left_index].cmp(&right_slice[right_index]) {
                std::cmp::Ordering::Less => {
                    if !predicate(left_slice[left_index]) {
                        return false;
                    }
                    left_index += 1;
                }
                std::cmp::Ordering::Greater => {
                    if !predicate(right_slice[right_index]) {
                        return false;
                    }
                    right_index += 1;
                }
                std::cmp::Ordering::Equal => {
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        left_slice[left_index..]
            .iter()
            .chain(&right_slice[right_index..])
            .all(|&register| predicate(register))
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
        entries
            .iter()
            .find_map(|&(entry_key, entry_value)| (entry_key == key).then_some(entry_value))
    }

    #[inline]
    fn insert(&mut self, key: VirtualRegisterId, value: VirtualRegisterId) {
        if !self.overflow.is_empty() {
            if let Some((_, existing)) = self
                .overflow
                .iter_mut()
                .find(|(entry_key, _)| *entry_key == key)
            {
                *existing = value;
            } else {
                self.overflow.push((key, value));
            }
            return;
        }
        let len = self.inline_len as usize;
        if let Some((_, existing)) = self.inline[..len]
            .iter_mut()
            .find(|(entry_key, _)| *entry_key == key)
        {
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

const MAX_ARM_CHAIN_LEN: usize = 4;

#[path = "if_convert/arm_lowering_and_branch_extract.rs"]
mod arm_lowering_and_branch_extract;
#[path = "if_convert/diamond_rewrite.rs"]
mod diamond_rewrite;
#[cfg(test)]
#[path = "if_convert/tests.rs"]
mod subst_target_set_tests;

pub(super) use arm_lowering_and_branch_extract::{
    is_unconditionally_total_imm_shift, merge_provenance_data,
};
pub(super) use diamond_rewrite::if_convert_diamonds_with_evidence_and_scratch;

#[derive(Default)]
struct FlagLivenessScratch {
    live_in: Vec<bool>,
    passes: Vec<bool>,
    pending: Vec<usize>,
    pred_counts: Vec<usize>,
    pred_offsets: Vec<usize>,
    pred_sources: Vec<usize>,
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
