//! CSR storage for the variable-width columns of executable machines.
//!
//! A builder owns its unfinished rows. At the module boundary, move each
//! column into one allocation in machine/block order. Clones of a finished
//! program share those columns. An optimizer editing one range detaches just
//! its rows, including when the original program is still being checked.

use crate::{Block, TerminalModule};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

const SLAB_RANGE_SEALED_BIT: u32 = 1 << 31;
const SLAB_RANGE_LEN_MASK: u32 = !SLAB_RANGE_SEALED_BIT;

pub struct ModuleSlab<T> {
    rows: Vec<T>,
}

/// Compact 16-byte wave-packed range handle (`Option<Arc<ModuleSlab<T>>>` +
/// `start: u32` + `len_and_flag: u32`). Unsealed unique ranges mutate in place
/// with amortized O(1) growth; wave packing seals all ranges in a wave into
/// one contiguous `Arc<ModuleSlab<T>>` with zero cross-wave sharing.
pub struct SlabRange<T> {
    slab: Option<Arc<ModuleSlab<T>>>,
    start: u32,
    len_and_flag: u32,
}

impl<T> Clone for SlabRange<T> {
    #[inline]
    fn clone(&self) -> Self {
        Self {
            slab: self.slab.as_ref().map(Arc::clone),
            start: self.start,
            len_and_flag: self.len_and_flag,
        }
    }
}

impl<T> Default for SlabRange<T> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T> From<Vec<T>> for SlabRange<T> {
    #[inline]
    fn from(rows: Vec<T>) -> Self {
        if rows.is_empty() {
            return Self::new();
        }
        let len = u32::try_from(rows.len()).expect("slab range length fits in u31");
        assert_eq!(
            len & SLAB_RANGE_SEALED_BIT,
            0,
            "slab range length exceeds u31"
        );
        Self {
            slab: Some(Arc::new(ModuleSlab { rows })),
            start: 0,
            len_and_flag: len,
        }
    }
}

impl<T> FromIterator<T> for SlabRange<T> {
    fn from_iter<I: IntoIterator<Item = T>>(rows: I) -> Self {
        Vec::from_iter(rows).into()
    }
}

impl<T> AsRef<[T]> for SlabRange<T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T> Deref for SlabRange<T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        match &self.slab {
            None => &[],
            Some(slab) => {
                let start = self.start as usize;
                let len = (self.len_and_flag & SLAB_RANGE_LEN_MASK) as usize;
                &slab.rows[start..start + len]
            }
        }
    }
}

impl<T: Clone> DerefMut for SlabRange<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        if self.is_empty() {
            return &mut [];
        }
        self.ensure_unique_vec().as_mut_slice()
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for SlabRange<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_slice().fmt(formatter)
    }
}

impl<T: PartialEq> PartialEq for SlabRange<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq> PartialEq<[T]> for SlabRange<T> {
    #[inline]
    fn eq(&self, other: &[T]) -> bool {
        self.as_slice() == other
    }
}

impl<T: PartialEq> PartialEq<Vec<T>> for SlabRange<T> {
    #[inline]
    fn eq(&self, other: &Vec<T>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for SlabRange<T> {}

impl<T: PartialOrd> PartialOrd for SlabRange<T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        self.as_slice().partial_cmp(other.as_slice())
    }
}

impl<T: Ord> Ord for SlabRange<T> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_slice().cmp(other.as_slice())
    }
}

impl<T: std::hash::Hash> std::hash::Hash for SlabRange<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

impl<T> SlabRange<T> {
    #[inline]
    pub const fn new() -> Self {
        Self {
            slab: None,
            start: 0,
            len_and_flag: 0,
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self
    }

    #[inline]
    pub const fn len(&self) -> usize {
        (self.len_and_flag & SLAB_RANGE_LEN_MASK) as usize
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        (self.len_and_flag & SLAB_RANGE_LEN_MASK) == 0
    }

    #[inline]
    pub const fn is_sealed(&self) -> bool {
        (self.len_and_flag & SLAB_RANGE_SEALED_BIT) != 0
    }

    /// True when this range owns an unsealed non-empty buffer (e.g. before wave
    /// packing or after an optimizer edit detached it from a shared `ModuleSlab`).
    #[inline]
    pub const fn is_building_non_empty(&self) -> bool {
        !self.is_empty() && !self.is_sealed()
    }

    /// Mutable access to an owned unsealed buffer without detaching a sealed slab.
    fn building_mut(&mut self) -> Option<&mut [T]> {
        if self.is_sealed() || self.start != 0 || self.is_empty() {
            return None;
        }
        let len = self.len();
        let slab = self.slab.as_mut()?;
        if Arc::strong_count(slab) != 1 || slab.rows.len() != len {
            return None;
        }
        Some(Arc::get_mut(slab)?.rows.as_mut_slice())
    }

    /// Re-homes a uniquely owned unsealed range onto a fresh exact-fit
    /// coordinator allocation while keeping it unsealed for in-place Stage 05b edits.
    pub fn rehome_unique(&mut self) {
        if self.is_sealed() || self.start != 0 {
            return;
        }
        let len = self.len();
        if len == 0 {
            self.slab = None;
            self.len_and_flag = 0;
            return;
        }
        if let Some(slab) = self.slab.as_mut()
            && Arc::strong_count(slab) == 1
            && slab.rows.len() == len
        {
            let rows = &mut Arc::get_mut(slab).expect("sole slab owner").rows;
            let mut fresh = Vec::with_capacity(len);
            fresh.append(rows);
            self.slab = Some(Arc::new(ModuleSlab { rows: fresh }));
        }
    }

    pub fn clear(&mut self) {
        self.slab = None;
        self.start = 0;
        self.len_and_flag = 0;
    }
}

impl<T: Clone> SlabRange<T> {
    fn ensure_unique_vec(&mut self) -> &mut Vec<T> {
        let len = self.len();
        let is_unique_unsealed = !self.is_sealed()
            && self.start == 0
            && self
                .slab
                .as_ref()
                .is_some_and(|slab| Arc::strong_count(slab) == 1 && slab.rows.len() == len);
        if !is_unique_unsealed {
            let rows = self.as_slice().to_vec();
            self.slab = Some(Arc::new(ModuleSlab { rows }));
            self.start = 0;
            self.len_and_flag = u32::try_from(len).expect("slab range length fits in u31");
        }
        &mut Arc::get_mut(self.slab.as_mut().expect("unique slab"))
            .expect("sole slab owner")
            .rows
    }

    pub fn edit_vec<R>(&mut self, edit: impl FnOnce(&mut Vec<T>) -> R) -> R {
        let result = edit(self.ensure_unique_vec());
        let new_len = self.slab.as_ref().map_or(0, |slab| slab.rows.len());
        if new_len == 0 {
            self.slab = None;
            self.start = 0;
            self.len_and_flag = 0;
        } else {
            let encoded = u32::try_from(new_len).expect("slab range length fits in u31");
            assert_eq!(
                encoded & SLAB_RANGE_SEALED_BIT,
                0,
                "slab range length exceeds u31"
            );
            self.len_and_flag = encoded;
        }
        result
    }

    pub fn push(&mut self, row: T) {
        self.edit_vec(|rows| rows.push(row));
    }

    pub fn truncate(&mut self, len: usize) {
        if self.len() > len {
            self.edit_vec(|rows| rows.truncate(len));
        }
    }

    pub fn retain(&mut self, keep: impl FnMut(&T) -> bool) {
        if !self.is_empty() {
            self.edit_vec(|rows| rows.retain(keep));
        }
    }

    pub fn pop(&mut self) -> Option<T> {
        if self.is_empty() {
            return None;
        }
        self.edit_vec(Vec::pop)
    }

    pub fn remove(&mut self, index: usize) -> T {
        self.edit_vec(|rows| rows.remove(index))
    }

    pub fn insert(&mut self, index: usize, row: T) {
        self.edit_vec(|rows| rows.insert(index, row));
    }

    pub fn into_vec(self) -> Vec<T> {
        let len = self.len();
        let sealed = self.is_sealed();
        let start = self.start;
        let Some(slab) = self.slab else {
            return Vec::new();
        };
        if !sealed && start == 0 && slab.rows.len() == len {
            match Arc::try_unwrap(slab) {
                Ok(inner) => return inner.rows,
                Err(shared) => return shared.rows[..len].to_vec(),
            }
        }
        let start = self.start as usize;
        slab.rows[start..start + len].to_vec()
    }
}

impl<T: Clone> Extend<T> for SlabRange<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, rows: I) {
        let mut iter = rows.into_iter();
        let Some(first) = iter.next() else {
            return;
        };
        self.edit_vec(|vec| {
            vec.push(first);
            vec.extend(iter);
        });
    }
}

impl<'rows, T> IntoIterator for &'rows SlabRange<T> {
    type Item = &'rows T;
    type IntoIter = std::slice::Iter<'rows, T>;
    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'rows, T: Clone> IntoIterator for &'rows mut SlabRange<T> {
    type Item = &'rows mut T;
    type IntoIter = std::slice::IterMut<'rows, T>;
    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl<T: Clone> IntoIterator for SlabRange<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.into_vec().into_iter()
    }
}

impl<T: Clone> ModuleSlab<T> {
    fn pack<'rows>(ranges: impl Iterator<Item = &'rows mut SlabRange<T>>)
    where
        T: 'rows,
    {
        let mut ranges: Vec<_> = ranges.filter(|range| !range.is_empty()).collect();
        if ranges.is_empty() {
            return;
        }
        let mut rows = Vec::with_capacity(ranges.iter().map(|range| range.len()).sum());
        let mut ends = Vec::with_capacity(ranges.len());
        for range in &mut ranges {
            rows.extend(std::mem::take(*range));
            ends.push(rows.len());
        }
        let slab = Arc::new(Self { rows });
        let mut start = 0;
        for (range, end) in ranges.into_iter().zip(ends) {
            let len = u32::try_from(end - start).expect("module slab length fits in u31");
            assert_eq!(
                len & SLAB_RANGE_SEALED_BIT,
                0,
                "module slab range length exceeds u31"
            );
            range.slab = Some(Arc::clone(&slab));
            range.start = u32::try_from(start).expect("module slab offset fits in u32");
            range.len_and_flag = len | SLAB_RANGE_SEALED_BIT;
            start = end;
        }
    }

    fn pack_dedup<'rows>(ranges: impl Iterator<Item = &'rows mut SlabRange<T>>)
    where
        T: 'rows + Eq + std::hash::Hash,
    {
        use std::hash::{BuildHasher, Hash, Hasher};
        let mut ranges: Vec<_> = ranges.filter(|range| !range.is_empty()).collect();
        if ranges.is_empty() {
            return;
        }
        let mut rows: Vec<T> = Vec::new();
        let mut slices: Vec<(u32, u32)> = Vec::with_capacity(ranges.len());
        let mut entries: Vec<(u64, u32, u32)> = Vec::new();
        let mut buckets: Vec<u32> = Vec::new();

        let hash_slice = |slice: &[T]| -> u64 {
            let mut hasher = arena::BuildIndexHasher.build_hasher();
            slice.len().hash(&mut hasher);
            for item in slice {
                item.hash(&mut hasher);
            }
            hasher.finish()
        };

        for range in &mut ranges {
            let slice = range.as_slice();
            let digest = hash_slice(slice);
            let mut found = None;
            if let Some(mask) = buckets.len().checked_sub(1) {
                let mut slot = (digest as usize) & mask;
                loop {
                    let raw = buckets[slot];
                    if raw == 0 {
                        break;
                    }
                    let (existing_hash, start, len) = entries[raw as usize - 1];
                    if existing_hash == digest
                        && len as usize == slice.len()
                        && &rows[start as usize..start as usize + len as usize] == slice
                    {
                        found = Some((start, len));
                        break;
                    }
                    slot = (slot + 1) & mask;
                }
            }
            if let Some(span) = found {
                slices.push(span);
                range.clear();
            } else {
                let start = u32::try_from(rows.len()).expect("dedup slab offset fits in u32");
                let len = u32::try_from(slice.len()).expect("dedup slab length fits in u31");
                assert_eq!(len & SLAB_RANGE_SEALED_BIT, 0);
                rows.extend(std::mem::take(*range));
                slices.push((start, len));
                let entry_index =
                    u32::try_from(entries.len() + 1).expect("dedup slab entries fit in u32");
                entries.push((digest, start, len));
                if buckets.len() * 7 < entries.len() * 10 {
                    let new_capacity = (entries.len() * 2).next_power_of_two().max(16);
                    let mask = new_capacity - 1;
                    let mut new_buckets = vec![0u32; new_capacity];
                    for (idx, &(entry_hash, _, _)) in entries.iter().enumerate() {
                        let mut slot = (entry_hash as usize) & mask;
                        while new_buckets[slot] != 0 {
                            slot = (slot + 1) & mask;
                        }
                        new_buckets[slot] = idx as u32 + 1;
                    }
                    buckets = new_buckets;
                } else {
                    let mask = buckets.len() - 1;
                    let mut slot = (digest as usize) & mask;
                    while buckets[slot] != 0 {
                        slot = (slot + 1) & mask;
                    }
                    buckets[slot] = entry_index;
                }
            }
        }

        let slab = Arc::new(Self { rows });
        for (range, (start, len)) in ranges.into_iter().zip(slices) {
            range.slab = Some(Arc::clone(&slab));
            range.start = start;
            range.len_and_flag = len | SLAB_RANGE_SEALED_BIT;
        }
    }
}

/// Packs variable-width `SlabRange<T>` slices from one wave into a single
/// contiguous shared `ModuleSlab<T>` allocation.
pub fn pack_slab_ranges<'rows, T: Clone + 'rows>(
    ranges: impl Iterator<Item = &'rows mut SlabRange<T>>,
) {
    ModuleSlab::pack(ranges);
}

/// Wave-packs and deduplicates identical `SlabRange<T>` slices into one
/// contiguous shared `ModuleSlab<T>` allocation without cross-wave sharing.
pub fn pack_slab_ranges_dedup<'rows, T: Clone + Eq + std::hash::Hash + 'rows>(
    ranges: impl Iterator<Item = &'rows mut SlabRange<T>>,
) {
    ModuleSlab::pack_dedup(ranges);
}

/// Compact 16-byte single-element wave-packed slab item (branchless `Deref`,
/// zero per-element `Box<T>`). Consolidates all items in a wave into one
/// contiguous `Arc<ModuleSlab<T>>`.
pub struct SlabItem<T> {
    slab: Arc<ModuleSlab<T>>,
    index: u32,
}

impl<T> Clone for SlabItem<T> {
    #[inline]
    fn clone(&self) -> Self {
        Self {
            slab: Arc::clone(&self.slab),
            index: self.index,
        }
    }
}

impl<T> SlabItem<T> {
    #[inline]
    pub fn new(value: T) -> Self {
        Self {
            slab: Arc::new(ModuleSlab { rows: vec![value] }),
            index: 0,
        }
    }

    #[inline]
    pub fn is_building(&self) -> bool {
        self.index == 0 && self.slab.rows.len() == 1 && Arc::strong_count(&self.slab) == 1
    }

    pub fn building_mut(&mut self) -> Option<&mut T> {
        if self.index != 0 || self.slab.rows.len() != 1 || Arc::strong_count(&self.slab) != 1 {
            return None;
        }
        Arc::get_mut(&mut self.slab)?.rows.first_mut()
    }
}

impl<T> From<T> for SlabItem<T> {
    #[inline]
    fn from(value: T) -> Self {
        Self::new(value)
    }
}

impl<T> AsRef<T> for SlabItem<T> {
    #[inline]
    fn as_ref(&self) -> &T {
        self
    }
}

impl<T> Deref for SlabItem<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        &self.slab.rows[self.index as usize]
    }
}

impl<T: Clone> DerefMut for SlabItem<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        let is_unique_single =
            self.index == 0 && self.slab.rows.len() == 1 && Arc::strong_count(&self.slab) == 1;
        if !is_unique_single {
            let value = self.slab.rows[self.index as usize].clone();
            self.slab = Arc::new(ModuleSlab { rows: vec![value] });
            self.index = 0;
        }
        &mut Arc::get_mut(&mut self.slab)
            .expect("sole slab item owner")
            .rows[0]
    }
}

impl<T: Clone> SlabItem<T> {
    pub fn into_inner(self) -> T {
        if self.index == 0 && self.slab.rows.len() == 1 {
            match Arc::try_unwrap(self.slab) {
                Ok(mut inner) => return inner.rows.pop().expect("slab item has one row"),
                Err(shared) => return shared.rows[0].clone(),
            }
        }
        self.slab.rows[self.index as usize].clone()
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for SlabItem<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(formatter)
    }
}

impl<T: PartialEq> PartialEq for SlabItem<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T: Eq> Eq for SlabItem<T> {}

impl<T: PartialOrd> PartialOrd for SlabItem<T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        (**self).partial_cmp(&**other)
    }
}

impl<T: Ord> Ord for SlabItem<T> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (**self).cmp(&**other)
    }
}

impl<T: std::hash::Hash> std::hash::Hash for SlabItem<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (**self).hash(state);
    }
}

pub fn pack_slab_items<'rows, T: Clone + 'rows>(
    items: impl Iterator<Item = &'rows mut SlabItem<T>>,
) {
    let mut items: Vec<_> = items.collect();
    if items.is_empty() {
        return;
    }
    let mut rows = Vec::with_capacity(items.len());
    for item in &mut items {
        if item.index == 0
            && item.slab.rows.len() == 1
            && Arc::strong_count(&item.slab) == 1
            && let Some(inner) = Arc::get_mut(&mut item.slab)
            && let Some(owned) = inner.rows.pop()
        {
            rows.push(owned);
        } else {
            rows.push(item.slab.rows[item.index as usize].clone());
        }
    }
    let slab = Arc::new(ModuleSlab { rows });
    for (index, item) in items.into_iter().enumerate() {
        item.slab = Arc::clone(&slab);
        item.index = u32::try_from(index).expect("slab item index fits in u32");
    }
}

/// Optional 16-byte wave-packed cold field (`Option<SlabItem<T>>` via `Arc`
/// non-null niche; zero allocations when `None`, zero per-element `Box<T>`).
pub struct SlabOption<T>(Option<SlabItem<T>>);

impl<T> Clone for SlabOption<T> {
    #[inline]
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<T> Default for SlabOption<T> {
    #[inline]
    fn default() -> Self {
        Self(None)
    }
}

impl<T> SlabOption<T> {
    #[inline]
    pub const fn none() -> Self {
        Self(None)
    }

    #[inline]
    pub fn some(value: T) -> Self {
        Self(Some(SlabItem::new(value)))
    }

    #[inline]
    pub const fn is_some(&self) -> bool {
        self.0.is_some()
    }

    #[inline]
    pub const fn is_none(&self) -> bool {
        self.0.is_none()
    }

    #[inline]
    pub fn is_building(&self) -> bool {
        self.0.as_ref().is_some_and(SlabItem::is_building)
    }

    #[inline]
    pub fn as_ref(&self) -> Option<&T> {
        self.0.as_deref()
    }

    #[inline]
    pub fn as_deref(&self) -> Option<&T> {
        self.0.as_deref()
    }
}

impl<T: Clone> SlabOption<T> {
    #[inline]
    pub fn as_mut(&mut self) -> Option<&mut T> {
        self.0.as_deref_mut()
    }

    #[inline]
    pub fn take(&mut self) -> Option<T> {
        self.0.take().map(SlabItem::into_inner)
    }

    #[inline]
    pub fn replace(&mut self, value: T) -> Option<T> {
        let previous = self.take();
        self.0 = Some(SlabItem::new(value));
        previous
    }

    #[inline]
    pub fn into_option(self) -> Option<T> {
        self.0.map(SlabItem::into_inner)
    }
}

impl<T> From<Option<T>> for SlabOption<T> {
    #[inline]
    fn from(value: Option<T>) -> Self {
        match value {
            Some(inner) => Self::some(inner),
            None => Self::none(),
        }
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for SlabOption<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_ref().fmt(formatter)
    }
}

impl<T: PartialEq> PartialEq for SlabOption<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_ref() == other.as_ref()
    }
}

impl<T: Eq> Eq for SlabOption<T> {}

impl<T: PartialOrd> PartialOrd for SlabOption<T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        self.as_ref().partial_cmp(&other.as_ref())
    }
}

impl<T: Ord> Ord for SlabOption<T> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_ref().cmp(&other.as_ref())
    }
}

impl<T: std::hash::Hash> std::hash::Hash for SlabOption<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_ref().hash(state);
    }
}

pub fn pack_slab_options<'rows, T: Clone + 'rows>(
    options: impl Iterator<Item = &'rows mut SlabOption<T>>,
) {
    pack_slab_items(options.filter_map(|option| option.0.as_mut()));
}

/// Compact 8-byte thin slice handle (`Option<Arc<Box<[T]>>>` via `Arc` non-null
/// niche). Empty lists occupy 8 bytes with zero heap allocation; non-empty lists
/// are deduplicated per wave onto coordinator pages by `pack_thin_lists_dedup`.
pub struct ThinList<T>(Option<Arc<Box<[T]>>>);

impl<T> Clone for ThinList<T> {
    #[inline]
    fn clone(&self) -> Self {
        Self(self.0.as_ref().map(Arc::clone))
    }
}

impl<T> Default for ThinList<T> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T> ThinList<T> {
    #[inline]
    pub const fn new() -> Self {
        Self(None)
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |inner| inner.len())
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        match &self.0 {
            None => &[],
            Some(inner) => inner,
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        self.0 = None;
    }
}

impl<T> From<Vec<T>> for ThinList<T> {
    #[inline]
    fn from(rows: Vec<T>) -> Self {
        if rows.is_empty() {
            Self(None)
        } else {
            Self(Some(Arc::new(rows.into_boxed_slice())))
        }
    }
}

impl<T> From<Box<[T]>> for ThinList<T> {
    #[inline]
    fn from(rows: Box<[T]>) -> Self {
        if rows.is_empty() {
            Self(None)
        } else {
            Self(Some(Arc::new(rows)))
        }
    }
}

impl<T: Clone> From<&[T]> for ThinList<T> {
    #[inline]
    fn from(rows: &[T]) -> Self {
        if rows.is_empty() {
            Self(None)
        } else {
            Self(Some(Arc::new(rows.to_vec().into_boxed_slice())))
        }
    }
}

impl<T: Clone> From<ThinList<T>> for Arc<[T]> {
    #[inline]
    fn from(list: ThinList<T>) -> Self {
        Arc::from(list.as_slice())
    }
}

impl<T: Clone + PartialEq> ThinList<T> {
    pub fn dedup(&mut self) {
        if self.len() > 1 {
            self.edit_vec(Vec::dedup);
        }
    }
}

impl<T> FromIterator<T> for ThinList<T> {
    fn from_iter<I: IntoIterator<Item = T>>(rows: I) -> Self {
        Vec::from_iter(rows).into()
    }
}

impl<T> AsRef<[T]> for ThinList<T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T> Deref for ThinList<T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T: Clone> DerefMut for ThinList<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        match &mut self.0 {
            None => &mut [],
            Some(inner) => Arc::make_mut(inner).as_mut(),
        }
    }
}

impl<T: Clone> ThinList<T> {
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self
    }

    pub fn extend_from_slice(&mut self, other: &[T]) {
        if other.is_empty() {
            return;
        }
        self.edit_vec(|rows| rows.extend_from_slice(other));
    }

    pub fn into_vec(self) -> Vec<T> {
        match self.0 {
            None => Vec::new(),
            Some(inner) => match Arc::try_unwrap(inner) {
                Ok(boxed) => boxed.into_vec(),
                Err(shared) => shared.as_ref().to_vec(),
            },
        }
    }

    pub fn edit_vec<R>(&mut self, edit: impl FnOnce(&mut Vec<T>) -> R) -> R {
        let mut rows = std::mem::take(self).into_vec();
        let result = edit(&mut rows);
        *self = Self::from(rows);
        result
    }

    pub fn push(&mut self, value: T) {
        self.edit_vec(|rows| rows.push(value));
    }

    pub fn truncate(&mut self, len: usize) {
        if self.len() > len {
            self.edit_vec(|rows| rows.truncate(len));
        }
    }

    pub fn retain(&mut self, keep: impl FnMut(&T) -> bool) {
        if !self.is_empty() {
            self.edit_vec(|rows| rows.retain(keep));
        }
    }

    pub fn pop(&mut self) -> Option<T> {
        if self.is_empty() {
            return None;
        }
        self.edit_vec(Vec::pop)
    }

    pub fn remove(&mut self, index: usize) -> T {
        self.edit_vec(|rows| rows.remove(index))
    }

    pub fn insert(&mut self, index: usize, value: T) {
        self.edit_vec(|rows| rows.insert(index, value));
    }
}

impl<T: Clone> Extend<T> for ThinList<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, rows: I) {
        let mut iter = rows.into_iter();
        let Some(first) = iter.next() else {
            return;
        };
        self.edit_vec(|vec| {
            vec.push(first);
            vec.extend(iter);
        });
    }
}

impl<'rows, T> IntoIterator for &'rows ThinList<T> {
    type Item = &'rows T;
    type IntoIter = std::slice::Iter<'rows, T>;
    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'rows, T: Clone> IntoIterator for &'rows mut ThinList<T> {
    type Item = &'rows mut T;
    type IntoIter = std::slice::IterMut<'rows, T>;
    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl<T: Clone> IntoIterator for ThinList<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.into_vec().into_iter()
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for ThinList<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_slice().fmt(formatter)
    }
}

impl<T: PartialEq> PartialEq for ThinList<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq> PartialEq<[T]> for ThinList<T> {
    #[inline]
    fn eq(&self, other: &[T]) -> bool {
        self.as_slice() == other
    }
}

impl<T: PartialEq> PartialEq<&[T]> for ThinList<T> {
    #[inline]
    fn eq(&self, other: &&[T]) -> bool {
        self.as_slice() == *other
    }
}

impl<T: PartialEq> PartialEq<Vec<T>> for ThinList<T> {
    #[inline]
    fn eq(&self, other: &Vec<T>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq, const N: usize> PartialEq<[T; N]> for ThinList<T> {
    #[inline]
    fn eq(&self, other: &[T; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq> PartialEq<ThinList<T>> for Vec<T> {
    #[inline]
    fn eq(&self, other: &ThinList<T>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq> PartialEq<ThinList<T>> for [T] {
    #[inline]
    fn eq(&self, other: &ThinList<T>) -> bool {
        self == other.as_slice()
    }
}

impl<T: PartialEq> PartialEq<ThinList<T>> for &[T] {
    #[inline]
    fn eq(&self, other: &ThinList<T>) -> bool {
        *self == other.as_slice()
    }
}

impl<T: Eq> Eq for ThinList<T> {}

impl<T: PartialOrd> PartialOrd for ThinList<T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        self.as_slice().partial_cmp(other.as_slice())
    }
}

impl<T: Ord> Ord for ThinList<T> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_slice().cmp(other.as_slice())
    }
}

impl<T: std::hash::Hash> std::hash::Hash for ThinList<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

/// Re-homes one non-empty `ThinList<T>` onto a fresh coordinator allocation so
/// worker-thread heap pages can be purged back to the OS.
pub fn rehome_thin_list<T: Clone>(list: &mut ThinList<T>) {
    if let Some(inner) = &list.0 {
        list.0 = Some(Arc::new(inner.as_ref().to_vec().into_boxed_slice()));
    }
}

/// Wave-deduplicates and re-homes non-empty `ThinList<T>` slices onto fresh
/// coordinator allocations without creating cross-wave refcount sharing.
pub fn pack_thin_lists_dedup<'rows, T: Clone + Eq + std::hash::Hash + 'rows>(
    lists: impl Iterator<Item = &'rows mut ThinList<T>>,
) {
    use std::hash::{BuildHasher, Hash, Hasher};
    let mut entries: Vec<(u64, Arc<Box<[T]>>)> = Vec::new();
    let mut buckets: Vec<u32> = Vec::new();
    let hash_slice = |slice: &[T]| -> u64 {
        let mut hasher = arena::BuildIndexHasher.build_hasher();
        slice.len().hash(&mut hasher);
        for item in slice {
            item.hash(&mut hasher);
        }
        hasher.finish()
    };
    for list in lists {
        if list.is_empty() {
            continue;
        }
        let slice = list.as_slice();
        let digest = hash_slice(slice);
        let mut matched: Option<Arc<Box<[T]>>> = None;
        if let Some(mask) = buckets.len().checked_sub(1) {
            let mut slot = (digest as usize) & mask;
            loop {
                let raw = buckets[slot];
                if raw == 0 {
                    break;
                }
                let (existing_hash, ref existing_arc) = entries[raw as usize - 1];
                if existing_hash == digest && existing_arc.as_ref().as_ref() == slice {
                    matched = Some(Arc::clone(existing_arc));
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
        if let Some(shared) = matched {
            list.0 = Some(shared);
        } else {
            let fresh = Arc::new(slice.to_vec().into_boxed_slice());
            list.0 = Some(Arc::clone(&fresh));
            let entry_index =
                u32::try_from(entries.len() + 1).expect("thin list dedup entries fit in u32");
            entries.push((digest, fresh));
            if buckets.len() * 7 < entries.len() * 10 {
                let new_capacity = (entries.len() * 2).next_power_of_two().max(16);
                let mask = new_capacity - 1;
                let mut new_buckets = vec![0u32; new_capacity];
                for (idx, (entry_hash, _)) in entries.iter().enumerate() {
                    let mut slot = (*entry_hash as usize) & mask;
                    while new_buckets[slot] != 0 {
                        slot = (slot + 1) & mask;
                    }
                    new_buckets[slot] = idx as u32 + 1;
                }
                buckets = new_buckets;
            } else {
                let mask = buckets.len() - 1;
                let mut slot = (digest as usize) & mask;
                while buckets[slot] != 0 {
                    slot = (slot + 1) & mask;
                }
                buckets[slot] = entry_index;
            }
        }
    }
}

/// Per-wave content-keyed open-addressed table for re-homing and deduplicating
/// `Arc<[StructuralPathSegment]>` slices onto fresh coordinator pages without
/// creating cross-wave refcount sharing.
struct PathArcRehomer {
    entries: Vec<(u64, Arc<[crate::StructuralPathSegment]>)>,
    buckets: Vec<u32>,
}

impl PathArcRehomer {
    fn enabled() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    fn hash_path(slice: &[crate::StructuralPathSegment]) -> u64 {
        use std::hash::{BuildHasher, Hash, Hasher};
        let mut hasher = arena::BuildIndexHasher.build_hasher();
        slice.len().hash(&mut hasher);
        for segment in slice {
            segment.hash(&mut hasher);
        }
        hasher.finish()
    }

    fn rehome(&mut self, path: &mut Arc<[crate::StructuralPathSegment]>) {
        let slice = path.as_ref();
        let digest = Self::hash_path(slice);
        if let Some(mask) = self.buckets.len().checked_sub(1) {
            let mut slot = (digest as usize) & mask;
            loop {
                let raw = self.buckets[slot];
                if raw == 0 {
                    break;
                }
                let (existing_hash, ref existing_arc) = self.entries[raw as usize - 1];
                if existing_hash == digest && existing_arc.as_ref() == slice {
                    *path = Arc::clone(existing_arc);
                    return;
                }
                slot = (slot + 1) & mask;
            }
        }
        let fresh: Arc<[crate::StructuralPathSegment]> = Arc::from(slice);
        *path = Arc::clone(&fresh);
        let entry_index =
            u32::try_from(self.entries.len() + 1).expect("path arc dedup entries fit in u32");
        self.entries.push((digest, fresh));
        if self.buckets.len() * 7 < self.entries.len() * 10 {
            let new_capacity = (self.entries.len() * 2).next_power_of_two().max(64);
            let mask = new_capacity - 1;
            let mut new_buckets = vec![0u32; new_capacity];
            for (index, (entry_hash, _)) in self.entries.iter().enumerate() {
                let mut slot = (*entry_hash as usize) & mask;
                while new_buckets[slot] != 0 {
                    slot = (slot + 1) & mask;
                }
                new_buckets[slot] = index as u32 + 1;
            }
            self.buckets = new_buckets;
        } else {
            let mask = self.buckets.len() - 1;
            let mut slot = (digest as usize) & mask;
            while self.buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
    }
}

/// Wave-local content-deduplicating interner for `ThinList<T>` slices.
/// Allocates fresh coordinator `Arc<Box<[T]>>` entries strictly within one wave
/// so worker pages purge cleanly and waves keep zero cross-wave refcount sharing.
struct ThinListDedup<T> {
    entries: Vec<(u64, Arc<Box<[T]>>)>,
    buckets: Vec<u32>,
}

impl<T> Default for ThinListDedup<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<T: Clone + Eq + std::hash::Hash> ThinListDedup<T> {
    fn hash_slice(slice: &[T]) -> u64 {
        use std::hash::{BuildHasher, Hash, Hasher};
        let mut hasher = arena::BuildIndexHasher.build_hasher();
        slice.len().hash(&mut hasher);
        for item in slice {
            item.hash(&mut hasher);
        }
        hasher.finish()
    }

    fn lookup(&self, digest: u64, slice: &[T]) -> Option<Arc<Box<[T]>>> {
        let mask = self.buckets.len().checked_sub(1)?;
        let mut slot = (digest as usize) & mask;
        loop {
            let raw = self.buckets[slot];
            if raw == 0 {
                return None;
            }
            let (existing_hash, ref existing_arc) = self.entries[raw as usize - 1];
            if existing_hash == digest && existing_arc.as_ref().as_ref() == slice {
                return Some(Arc::clone(existing_arc));
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert_boxed(&mut self, digest: u64, boxed: Box<[T]>) -> Arc<Box<[T]>> {
        let fresh = Arc::new(boxed);
        let entry_index =
            u32::try_from(self.entries.len() + 1).expect("thin list dedup entries fit in u32");
        self.entries.push((digest, Arc::clone(&fresh)));
        if self.buckets.len() * 7 < self.entries.len() * 10 {
            let new_capacity = (self.entries.len() * 2).next_power_of_two().max(16);
            let mask = new_capacity - 1;
            let mut new_buckets = vec![0u32; new_capacity];
            for (index, (entry_hash, _)) in self.entries.iter().enumerate() {
                let mut slot = (*entry_hash as usize) & mask;
                while new_buckets[slot] != 0 {
                    slot = (slot + 1) & mask;
                }
                new_buckets[slot] = index as u32 + 1;
            }
            self.buckets = new_buckets;
        } else {
            let mask = self.buckets.len() - 1;
            let mut slot = (digest as usize) & mask;
            while self.buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
        fresh
    }

    fn intern_list(&mut self, list: &mut ThinList<T>) {
        if list.is_empty() {
            list.0 = None;
            return;
        }
        let slice = list.as_slice();
        let digest = Self::hash_slice(slice);
        let shared = match self.lookup(digest, slice) {
            Some(existing) => existing,
            None => self.insert_boxed(digest, slice.to_vec().into_boxed_slice()),
        };
        list.0 = Some(shared);
    }

    fn intern_owned(&mut self, items: Vec<T>, list: &mut ThinList<T>) {
        if items.is_empty() {
            list.0 = None;
            return;
        }
        let digest = Self::hash_slice(&items);
        let shared = match self.lookup(digest, &items) {
            Some(existing) => existing,
            None => self.insert_boxed(digest, items.into_boxed_slice()),
        };
        list.0 = Some(shared);
    }
}

struct WaveDedup {
    path_arcs: PathArcRehomer,
    paths: ThinListDedup<crate::StructuralPathSegment>,
    domains: ThinListDedup<semantic_vocabulary::StructuralDomainId>,
    path_qualifications: ThinListDedup<crate::StructuralPathQualification>,
    qualification_establishments: ThinListDedup<crate::ResultQualificationEstablishment>,
    claim_bindings: ThinListDedup<crate::StructuralResultClaimBinding>,
    values: ThinListDedup<semantic_vocabulary::ValueId>,
    obligations: ThinListDedup<semantic_vocabulary::ObligationId>,
    structural_arguments: ThinListDedup<crate::StructuralArgument>,
    claim_transfers: ThinListDedup<crate::ClaimTransfer>,
    cleanup_actions: ThinListDedup<crate::TerminalAffineCleanupAction>,
    crash_routes: ThinListDedup<crate::CrashRouteBucket>,
    completion_receipts: ThinListDedup<crate::CompletionReceipt>,
}

impl WaveDedup {
    fn new() -> Self {
        Self {
            path_arcs: PathArcRehomer::enabled(),
            paths: ThinListDedup::default(),
            domains: ThinListDedup::default(),
            path_qualifications: ThinListDedup::default(),
            qualification_establishments: ThinListDedup::default(),
            claim_bindings: ThinListDedup::default(),
            values: ThinListDedup::default(),
            obligations: ThinListDedup::default(),
            structural_arguments: ThinListDedup::default(),
            claim_transfers: ThinListDedup::default(),
            cleanup_actions: ThinListDedup::default(),
            crash_routes: ThinListDedup::default(),
            completion_receipts: ThinListDedup::default(),
        }
    }
}

fn trim_vec_mode<T>(items: &mut Vec<T>, rehome: bool) {
    if items.is_empty() {
        if items.capacity() > 0 {
            *items = Vec::new();
        }
        return;
    }
    if rehome {
        let mut fresh = Vec::with_capacity(items.len());
        fresh.append(items);
        *items = fresh;
    } else {
        let count = items.len();
        let capacity = items.capacity();
        if capacity > count && capacity >= 4 {
            items.shrink_to_fit();
        }
    }
}

fn trim_vec<T>(items: &mut Vec<T>) {
    trim_vec_mode(items, true);
}

fn rehome_cloned_vec<T: Clone>(items: &mut Vec<T>) {
    if items.is_empty() {
        if items.capacity() > 0 {
            *items = Vec::new();
        }
        return;
    }
    *items = items.clone();
}

fn rehome_cloned_option<T: Clone>(slot: &mut Option<T>) {
    if let Some(inner) = slot.as_mut() {
        *inner = inner.clone();
    }
}

fn rehome_path_qualifications_thin(
    items: &mut ThinList<crate::StructuralPathQualification>,
    dedup: &mut WaveDedup,
) {
    if items.is_empty() {
        items.0 = None;
        return;
    }
    let mut owned = items.as_slice().to_vec();
    for item in &mut owned {
        dedup.path_arcs.rehome(&mut item.path);
    }
    dedup.path_qualifications.intern_owned(owned, items);
}

fn rehome_claim_bindings_thin(
    items: &mut ThinList<crate::StructuralResultClaimBinding>,
    dedup: &mut WaveDedup,
) {
    if items.is_empty() {
        items.0 = None;
        return;
    }
    let mut owned = items.as_slice().to_vec();
    for item in &mut owned {
        dedup.path_arcs.rehome(&mut item.path);
    }
    dedup.claim_bindings.intern_owned(owned, items);
}

fn rehome_claim_bindings_vec(
    items: &mut Vec<crate::StructuralResultClaimBinding>,
    dedup: &mut WaveDedup,
) {
    trim_vec(items);
    for item in items.iter_mut() {
        dedup.path_arcs.rehome(&mut item.path);
    }
}

fn trim_structural_argument(argument: &mut crate::StructuralArgument, dedup: &mut WaveDedup) {
    dedup.paths.intern_list(&mut argument.path);
}

fn trim_structural_arguments_vec(
    arguments: &mut Vec<crate::StructuralArgument>,
    dedup: &mut WaveDedup,
) {
    trim_vec(arguments);
    for argument in arguments.iter_mut() {
        trim_structural_argument(argument, dedup);
    }
}

fn trim_structural_arguments_thin(
    arguments: &mut ThinList<crate::StructuralArgument>,
    dedup: &mut WaveDedup,
) {
    if arguments.is_empty() {
        arguments.0 = None;
        return;
    }
    let mut owned = arguments.as_slice().to_vec();
    for argument in &mut owned {
        trim_structural_argument(argument, dedup);
    }
    dedup.structural_arguments.intern_owned(owned, arguments);
}

fn trim_claim_transfers_vec(transfers: &mut Vec<crate::ClaimTransfer>, dedup: &mut WaveDedup) {
    trim_vec(transfers);
    for transfer in transfers.iter_mut() {
        dedup.paths.intern_list(&mut transfer.path);
    }
}

fn trim_claim_transfers_thin(
    transfers: &mut ThinList<crate::ClaimTransfer>,
    dedup: &mut WaveDedup,
) {
    if transfers.is_empty() {
        transfers.0 = None;
        return;
    }
    let mut owned = transfers.as_slice().to_vec();
    for transfer in &mut owned {
        dedup.paths.intern_list(&mut transfer.path);
    }
    dedup.claim_transfers.intern_owned(owned, transfers);
}

fn trim_crash_routes_vec(routes: &mut Vec<crate::CrashRouteBucket>) {
    trim_vec(routes);
    for route in routes.iter_mut() {
        trim_vec(&mut route.alternatives);
    }
}

fn trim_crash_routes_thin(routes: &mut ThinList<crate::CrashRouteBucket>, dedup: &mut WaveDedup) {
    if routes.is_empty() {
        routes.0 = None;
        return;
    }
    let mut owned = routes.as_slice().to_vec();
    for route in &mut owned {
        trim_vec(&mut route.alternatives);
    }
    dedup.crash_routes.intern_owned(owned, routes);
}

fn trim_cleanup_actions_thin(
    actions: &mut ThinList<crate::TerminalAffineCleanupAction>,
    dedup: &mut WaveDedup,
) {
    if actions.is_empty() {
        actions.0 = None;
        return;
    }
    let mut owned = actions.as_slice().to_vec();
    for action in &mut owned {
        match action {
            crate::TerminalAffineCleanupAction::DiscardRoot(_)
            | crate::TerminalAffineCleanupAction::RetireHome(_) => {}
            crate::TerminalAffineCleanupAction::DiscardResidual(discard) => {
                trim_vec(&mut discard.path);
            }
            crate::TerminalAffineCleanupAction::InvokeOwned(cleanup) => {
                trim_structural_argument(&mut cleanup.subject, dedup);
                trim_claim_transfers_vec(&mut cleanup.claim_transfers, dedup);
                trim_vec(&mut cleanup.requirement_obligations);
            }
        }
    }
    dedup.cleanup_actions.intern_owned(owned, actions);
}

fn trim_successor_edge(edge: &mut crate::SuccessorEdge, dedup: &mut WaveDedup) {
    dedup.values.intern_list(&mut edge.arguments);
    rehome_thin_list(&mut edge.erased_arguments);
    rehome_thin_list(&mut edge.erased_proof_arguments);
    trim_structural_arguments_thin(&mut edge.structural_arguments, dedup);
    trim_cleanup_actions_thin(&mut edge.cleanup_actions, dedup);
}

fn trim_structural_operation_result(
    structural: &mut crate::StructuralOperationResult,
    dedup: &mut WaveDedup,
) {
    dedup.domains.intern_list(&mut structural.qualifications);
    rehome_path_qualifications_thin(&mut structural.projected_qualifications, dedup);
    rehome_path_qualifications_thin(&mut structural.additional_input_qualifications, dedup);
    dedup
        .qualification_establishments
        .intern_list(&mut structural.qualification_establishments);
    rehome_claim_bindings_thin(&mut structural.claims, dedup);
}

fn trim_operation(operation: &mut crate::Operation, dedup: &mut WaveDedup, include_sealed: bool) {
    if let crate::OperationResult::Structural(item) = &mut operation.result {
        if include_sealed {
            trim_structural_operation_result(item, dedup);
        } else if let Some(structural) = item.building_mut() {
            trim_structural_operation_result(structural, dedup);
        }
    }
    match &mut operation.kind {
        crate::OperationKind::CallStructuralWithScalarArguments {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            selected_evidence,
            ..
        } => {
            dedup.values.intern_list(arguments);
            rehome_thin_list(erased_arguments);
            rehome_thin_list(erased_proof_arguments);
            trim_structural_arguments_thin(structural_arguments, dedup);
            trim_claim_transfers_thin(claim_transfers, dedup);
            dedup.obligations.intern_list(requirement_obligations);
            trim_crash_routes_thin(crash_continuations, dedup);
            rehome_thin_list(selected_evidence);
        }
        crate::OperationKind::CallStructural {
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            selected_evidence,
            ..
        } => {
            trim_structural_arguments_thin(structural_arguments, dedup);
            trim_claim_transfers_thin(claim_transfers, dedup);
            dedup.obligations.intern_list(requirement_obligations);
            trim_crash_routes_thin(crash_continuations, dedup);
            rehome_thin_list(selected_evidence);
        }
        crate::OperationKind::CallUnit {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        }
        | crate::OperationKind::CallStructuralScalar {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        }
        | crate::OperationKind::CallMachine {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        } => {
            dedup.values.intern_list(arguments);
            rehome_thin_list(erased_arguments);
            rehome_thin_list(erased_proof_arguments);
            trim_structural_arguments_thin(structural_arguments, dedup);
            trim_claim_transfers_thin(claim_transfers, dedup);
            dedup.obligations.intern_list(requirement_obligations);
            trim_crash_routes_thin(crash_continuations, dedup);
        }
        crate::OperationKind::Call {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            requirement_obligations,
            crash_continuations,
            ..
        } => {
            dedup.values.intern_list(arguments);
            rehome_thin_list(erased_arguments);
            rehome_thin_list(erased_proof_arguments);
            dedup.obligations.intern_list(requirement_obligations);
            trim_crash_routes_thin(crash_continuations, dedup);
        }
        crate::OperationKind::BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            requirement_obligations,
            ..
        } => {
            dedup.values.intern_list(arguments);
            trim_structural_arguments_thin(structural_arguments, dedup);
            if !completion_receipts.is_empty() {
                let mut owned = completion_receipts.as_slice().to_vec();
                for receipt in &mut owned {
                    dedup.paths.intern_list(&mut receipt.path);
                }
                dedup
                    .completion_receipts
                    .intern_owned(owned, completion_receipts);
            }
            dedup.obligations.intern_list(requirement_obligations);
        }
        crate::OperationKind::EstablishRecord { fields }
        | crate::OperationKind::EstablishStructuralCase { fields, .. } => {
            trim_vec(fields);
        }
        crate::OperationKind::EstablishScalarCase { fields, .. } => {
            trim_vec(fields);
        }
        crate::OperationKind::EstablishByteSequenceLiteral {
            bytes,
            qualifications,
            ..
        } => {
            trim_vec(bytes);
            trim_vec(qualifications);
        }
        crate::OperationKind::EstablishScalarArray { elements } => {
            trim_vec(elements);
        }
        crate::OperationKind::EstablishStructuralArray { elements } => {
            trim_structural_arguments_vec(elements, dedup);
        }
        crate::OperationKind::StoreStructuralField { path, value, .. } => {
            trim_vec(path);
            trim_structural_argument(value, dedup);
        }
        crate::OperationKind::PrimitiveScalarRead { path, .. }
        | crate::OperationKind::StructuralByteSequenceFieldLength { path, .. }
        | crate::OperationKind::StructuralByteSequenceFieldByteStore { path, .. }
        | crate::OperationKind::WriteOnlyPrimitiveStore { path, .. }
        | crate::OperationKind::StructuralByteSequenceFieldStore { path, .. }
        | crate::OperationKind::StructuralByteViewFieldStore { path, .. }
        | crate::OperationKind::StructuralByteSequenceFieldRead { path, .. }
        | crate::OperationKind::StructuralScalarFieldStore { path, .. }
        | crate::OperationKind::MoveStructuralField { path, .. }
        | crate::OperationKind::StructuralLeafCopy { path, .. }
        | crate::OperationKind::ReleaseReference { path, .. }
        | crate::OperationKind::StructuralCaseMembership { path, .. }
        | crate::OperationKind::AtomicAccess { path, .. } => {
            trim_vec(path);
        }
        crate::OperationKind::ScalarStructuralField { path, .. }
        | crate::OperationKind::StructuralCaseLeafCopy { path, .. } => {
            trim_vec(path);
        }
        crate::OperationKind::EstablishReference { source, .. }
        | crate::OperationKind::EstablishAccessReference { source, .. }
        | crate::OperationKind::MoveStructuralValue { source }
        | crate::OperationKind::UpgradeMutability { source }
        | crate::OperationKind::ReclassifyStorage { source }
        | crate::OperationKind::StorageAddress { source }
        | crate::OperationKind::StorageAlignment { source }
        | crate::OperationKind::FixedArrayLength { source }
        | crate::OperationKind::ByteSequenceLength { source }
        | crate::OperationKind::ByteSequenceRead { source, .. }
        | crate::OperationKind::ByteSequenceSubslice { source, .. }
        | crate::OperationKind::EstablishElementView { source, .. }
        | crate::OperationKind::EstablishMutableElementView { source, .. }
        | crate::OperationKind::ElementViewLength { source }
        | crate::OperationKind::ElementViewSubslice { source, .. }
        | crate::OperationKind::ElementViewFixedArray { source, .. } => {
            trim_structural_argument(source, dedup);
        }
        crate::OperationKind::ElementViewRead { source, path, .. } => {
            trim_structural_argument(source, dedup);
            trim_vec(path);
        }
        crate::OperationKind::ElementViewWrite {
            destination, path, ..
        } => {
            trim_structural_argument(destination, dedup);
            trim_vec(path);
        }
        crate::OperationKind::ByteSequenceWrite { destination, .. } => {
            trim_structural_argument(destination, dedup);
        }
        crate::OperationKind::DecomposeStructuralValue { subject } => {
            trim_structural_argument(subject, dedup);
        }
        crate::OperationKind::TransformContent {
            source,
            parents,
            derivations,
        } => {
            trim_structural_argument(source, dedup);
            trim_structural_arguments_vec(parents, dedup);
            trim_vec(derivations);
        }
        crate::OperationKind::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            ..
        } => {
            trim_structural_argument(gdt, dedup);
            trim_structural_argument(task_state, dedup);
            trim_structural_argument(scratch, dedup);
        }
        crate::OperationKind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
            trim_structural_argument(gdt, dedup);
            trim_structural_argument(scratch, dedup);
        }
        crate::OperationKind::PackedIntegerUnary { source, .. }
        | crate::OperationKind::PackedFloatUnary { source, .. }
        | crate::OperationKind::GlobalDescriptorTable { source, .. }
        | crate::OperationKind::FxState { source, .. }
        | crate::OperationKind::ReleaseActivationClaim { source, .. }
        | crate::OperationKind::SplitActivationClaim { source, .. } => {
            trim_structural_argument(source, dedup);
        }
        crate::OperationKind::PackedIntegerBinary { left, right, .. }
        | crate::OperationKind::PackedFloatBinary { left, right, .. } => {
            trim_structural_argument(left, dedup);
            trim_structural_argument(right, dedup);
        }
        crate::OperationKind::PackedIntegerTernary { a, b, c, .. }
        | crate::OperationKind::PackedFloatTernary { a, b, c, .. } => {
            trim_structural_argument(a, dedup);
            trim_structural_argument(b, dedup);
            trim_structural_argument(c, dedup);
        }
        crate::OperationKind::MergeActivationClaim { lower, upper, .. } => {
            trim_structural_argument(lower, dedup);
            trim_structural_argument(upper, dedup);
        }
        crate::OperationKind::CpuSupports { .. }
        | crate::OperationKind::ReadTaskRegister { .. }
        | crate::OperationKind::ReadSegmentSelector { .. }
        | crate::OperationKind::ReadScalarApplication { .. }
        | crate::OperationKind::EstablishNativeCodeLayout { .. }
        | crate::OperationKind::MachineAddress { .. }
        | crate::OperationKind::BorrowAt { .. }
        | crate::OperationKind::EstablishActivationClaim { .. }
        | crate::OperationKind::EstablishZeroedStructural {}
        | crate::OperationKind::EstablishStructuralLocal {}
        | crate::OperationKind::EstablishPrimitiveLocal { .. }
        | crate::OperationKind::EstablishTrivialAffineLocal { .. }
        | crate::OperationKind::ByteSequenceStore { .. }
        | crate::OperationKind::EstablishByteSequenceConcatenation { .. }
        | crate::OperationKind::ByteSequencePredicate { .. }
        | crate::OperationKind::ByteSequenceEqual { .. }
        | crate::OperationKind::SelectMachine { .. }
        | crate::OperationKind::PortWrite { .. }
        | crate::OperationKind::RegisterAccess { .. }
        | crate::OperationKind::IntegerConstant { .. }
        | crate::OperationKind::BooleanConstant { .. }
        | crate::OperationKind::IeeeFloatConstant { .. }
        | crate::OperationKind::FloatResultPolicy { .. }
        | crate::OperationKind::IeeeFloatCompare { .. }
        | crate::OperationKind::ScalarRepresentationView { .. }
        | crate::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | crate::OperationKind::BooleanNot { .. }
        | crate::OperationKind::BooleanEqual { .. }
        | crate::OperationKind::IntegerEqual { .. }
        | crate::OperationKind::IntegerLessThan { .. }
        | crate::OperationKind::IntegerLessOrEqual { .. }
        | crate::OperationKind::IntegerBitwiseNot { .. }
        | crate::OperationKind::IntegerBitOp { .. }
        | crate::OperationKind::IntegerWiden { .. }
        | crate::OperationKind::IntegerExactCast { .. }
        | crate::OperationKind::IntegerBitwiseAnd { .. }
        | crate::OperationKind::IntegerBitwiseOr { .. }
        | crate::OperationKind::IntegerBitwiseXor { .. }
        | crate::OperationKind::WrappingIntegerShiftLeft { .. }
        | crate::OperationKind::WrappingIntegerShiftRight { .. }
        | crate::OperationKind::ExactIntegerShiftLeft { .. }
        | crate::OperationKind::ExactIntegerShiftRight { .. }
        | crate::OperationKind::ExactIntegerAdd { .. }
        | crate::OperationKind::ExactIntegerSubtract { .. }
        | crate::OperationKind::ExactIntegerMultiply { .. }
        | crate::OperationKind::ExactIntegerDivide { .. }
        | crate::OperationKind::ExactIntegerRemainder { .. }
        | crate::OperationKind::WrappingIntegerDivide { .. }
        | crate::OperationKind::WrappingIntegerRemainder { .. }
        | crate::OperationKind::SaturatingIntegerDivide { .. }
        | crate::OperationKind::SaturatingIntegerRemainder { .. }
        | crate::OperationKind::WrappingIntegerAdd { .. }
        | crate::OperationKind::SaturatingIntegerAdd { .. }
        | crate::OperationKind::WrappingIntegerSubtract { .. }
        | crate::OperationKind::SaturatingIntegerSubtract { .. }
        | crate::OperationKind::WrappingIntegerMultiply { .. }
        | crate::OperationKind::SaturatingIntegerMultiply { .. }
        | crate::OperationKind::TrappingInteger { .. }
        | crate::OperationKind::AtomicFence { .. }
        | crate::OperationKind::ScalarSelect { .. }
        | crate::OperationKind::ScalarClassify { .. }
        | crate::OperationKind::ScalarDeclassify { .. } => {}
    }
}

fn trim_terminator(
    terminator: &mut crate::Terminator,
    dedup: &mut WaveDedup,
    include_sealed: bool,
) {
    match terminator {
        crate::Terminator::EliminateEmpty { path, .. } => {
            trim_vec(path);
        }
        crate::Terminator::InvokeNoNormal {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        } => {
            dedup.values.intern_list(arguments);
            rehome_thin_list(erased_arguments);
            rehome_thin_list(erased_proof_arguments);
            trim_structural_arguments_thin(structural_arguments, dedup);
            trim_claim_transfers_thin(claim_transfers, dedup);
            dedup.obligations.intern_list(requirement_obligations);
            trim_crash_routes_thin(crash_continuations, dedup);
        }
        crate::Terminator::ExternalCompletion {
            arguments,
            structural_arguments,
            requirement_obligations,
            frontier_lower_bound,
            ..
        } => {
            dedup.values.intern_list(arguments);
            trim_structural_arguments_thin(structural_arguments, dedup);
            dedup.obligations.intern_list(requirement_obligations);
            rehome_thin_list(frontier_lower_bound);
        }
        crate::Terminator::Jump {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            cleanup_actions,
            ..
        } => {
            dedup.values.intern_list(arguments);
            rehome_thin_list(erased_arguments);
            rehome_thin_list(erased_proof_arguments);
            trim_structural_arguments_thin(structural_arguments, dedup);
            trim_cleanup_actions_thin(cleanup_actions, dedup);
        }
        crate::Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            if include_sealed {
                trim_successor_edge(when_true, dedup);
                trim_successor_edge(when_false, dedup);
            } else {
                if let Some(edge) = when_true.building_mut() {
                    trim_successor_edge(edge, dedup);
                }
                if let Some(edge) = when_false.building_mut() {
                    trim_successor_edge(edge, dedup);
                }
            }
        }
        crate::Terminator::StructuralCase { path, cases, .. } => {
            trim_vec(path);
            trim_vec(cases);
            for case in cases.iter_mut() {
                trim_vec(&mut case.payload_fields);
                trim_structural_arguments_vec(&mut case.structural_arguments, dedup);
                trim_cleanup_actions_thin(&mut case.cleanup_actions, dedup);
            }
        }
        crate::Terminator::Return {
            cleanup_actions, ..
        }
        | crate::Terminator::ReturnUnit {
            cleanup_actions, ..
        } => {
            trim_cleanup_actions_thin(cleanup_actions, dedup);
        }
        crate::Terminator::ReturnStructural {
            returned_claims,
            cleanup_actions,
            ..
        } => {
            rehome_claim_bindings_vec(returned_claims, dedup);
            trim_cleanup_actions_thin(cleanup_actions, dedup);
        }
        crate::Terminator::Crash {
            site_guard,
            frontier_lower_bound,
            ..
        } => {
            trim_vec(site_guard);
            trim_vec(frontier_lower_bound);
        }
        crate::Terminator::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            trim_vec(operands);
            if let Some(registers) = restored_registers {
                trim_structural_argument(registers, dedup);
            }
        }
    }
}

fn trim_structural_parameter(
    parameter: &mut crate::StructuralParameterDeclaration,
    dedup: &mut WaveDedup,
) {
    dedup.domains.intern_list(&mut parameter.qualifications);
    rehome_path_qualifications_thin(&mut parameter.projected_qualifications, dedup);
    rehome_path_qualifications_thin(&mut parameter.additional_input_qualifications, dedup);
}

fn trim_contract(contract: &mut crate::MachineContract, dedup: &mut WaveDedup) {
    if let Some(declaration) = &mut contract.declaration {
        trim_vec(&mut declaration.parameter_types);
    }
    trim_vec(&mut contract.parameters);
    trim_vec(&mut contract.parameter_order);
    trim_vec(&mut contract.structural_parameters);
    for parameter in &mut contract.structural_parameters {
        trim_structural_parameter(parameter, dedup);
    }
    if let crate::TerminalMachineResult::Structural(result) = &mut contract.result {
        dedup.domains.intern_list(&mut result.qualifications);
        rehome_path_qualifications_thin(&mut result.projected_qualifications, dedup);
        rehome_thin_list(&mut result.reference_sources);
    }
    if let Some(lifetimes) = &mut contract.result_lifetimes {
        trim_vec(lifetimes);
    }
    trim_vec(&mut contract.entry_claims);
    for claim in &mut contract.entry_claims {
        dedup.paths.intern_list(&mut claim.path);
    }
    if let Some(reach) = &mut contract.declared_service_reach {
        trim_vec(reach);
    }
    if let Some(entries) = &mut contract.declared_synchronous_entries {
        trim_vec(entries);
    }
    if let Some(routes) = &mut contract.declared_crash_routes {
        trim_crash_routes_vec(routes);
    }
    trim_vec(&mut contract.published_service_ceiling);
    trim_vec(&mut contract.published_synchronous_entries);
    if let Some(writes) = &mut contract.published_writes {
        trim_vec(writes);
        for (_, fields) in writes.iter_mut() {
            trim_vec(fields);
        }
    }
    if let Some(application) = contract.closed_reach_application.as_mut() {
        *application = application.clone();
    }
    rehome_cloned_vec(&mut contract.content_entry_claims);
    trim_crash_routes_vec(&mut contract.crash_routes);
    trim_vec(&mut contract.erased_scalar_formals);
    trim_vec(&mut contract.erased_proof_formals);
    rehome_cloned_vec(&mut contract.membership_requires);
    rehome_cloned_vec(&mut contract.membership_ensures);
    rehome_cloned_vec(&mut contract.termination_premises);
    rehome_cloned_vec(&mut contract.requires);
    rehome_cloned_vec(&mut contract.source_checked_requires);
    rehome_cloned_vec(&mut contract.ensures);
    rehome_cloned_vec(&mut contract.outcome_specific_ensures);
}

fn trim_block_contents(block: &mut crate::Block, dedup: &mut WaveDedup, include_sealed: bool) {
    rehome_thin_list(&mut block.erased_scalar_formals);
    rehome_thin_list(&mut block.erased_proof_formals);
    if let Some(crate::AssemblyExitConstraint::Adjacent { registers, .. }) =
        &mut block.assembly_exit
    {
        rehome_thin_list(registers);
    }
    if include_sealed {
        for parameter in &mut block.structural_parameters {
            trim_structural_parameter(parameter, dedup);
        }
        for operation in &mut block.operations {
            trim_operation(operation, dedup, true);
        }
    } else {
        if let Some(parameters) = block.structural_parameters.building_mut() {
            for parameter in parameters {
                trim_structural_parameter(parameter, dedup);
            }
        }
        if let Some(operations) = block.operations.building_mut() {
            for operation in operations {
                trim_operation(operation, dedup, false);
            }
        }
    }
    trim_terminator(&mut block.terminator, dedup, include_sealed);
}

fn compact_machine_inner_vecs(
    machine: &mut crate::TerminalMachine,
    dedup: &mut WaveDedup,
    include_sealed: bool,
) {
    trim_contract(&mut machine.contract, dedup);
    if include_sealed {
        for block in &mut machine.blocks {
            trim_block_contents(block, dedup, true);
        }
        for claim in &mut machine.block_entry_claims {
            dedup.paths.intern_list(&mut claim.path);
        }
        for completion in &mut machine.loan_completions {
            trim_vec(&mut completion.path);
            rehome_claim_bindings_vec(&mut completion.claims, dedup);
        }
        rehome_cloned_option(&mut machine.ranked_scc);
        for reshuffle in &mut machine.content_identity_reshuffles {
            *reshuffle = reshuffle.clone();
        }
        for composition in &mut machine.content_partition_compositions {
            *composition = composition.clone();
        }
    } else {
        if let Some(blocks) = machine.blocks.building_mut() {
            for block in blocks {
                trim_block_contents(block, dedup, false);
            }
        }
        if let Some(claims) = machine.block_entry_claims.building_mut() {
            for claim in claims {
                dedup.paths.intern_list(&mut claim.path);
            }
        }
        if let Some(completions) = machine.loan_completions.building_mut() {
            for completion in completions {
                trim_vec(&mut completion.path);
                rehome_claim_bindings_vec(&mut completion.claims, dedup);
            }
        }
        rehome_cloned_option(&mut machine.ranked_scc);
        if let Some(reshuffles) = machine.content_identity_reshuffles.building_mut() {
            for reshuffle in reshuffles {
                *reshuffle = reshuffle.clone();
            }
        }
        if let Some(compositions) = machine.content_partition_compositions.building_mut() {
            for composition in compositions {
                *composition = composition.clone();
            }
        }
    }
}

/// One independent module-level declaration table re-home job.
pub enum DeclarationRehomeTask<'a> {
    Access(&'a mut crate::AccessDeclarations),
    Execution(&'a mut crate::ExecutionDeclarations),
    Proofs(&'a mut crate::ProgramProofs),
    Interfaces(&'a mut crate::ProgramInterfaces),
    Layouts(&'a mut crate::LayoutDeclarations),
    Types(&'a mut crate::TypeDeclarations),
    Scalars(&'a mut crate::ScalarDeclarations),
}

impl DeclarationRehomeTask<'_> {
    pub fn run(self) {
        match self {
            Self::Access(access) => *access = access.clone(),
            Self::Execution(execution) => *execution = execution.clone(),
            Self::Proofs(proofs) => *proofs = proofs.clone(),
            Self::Interfaces(interfaces) => *interfaces = interfaces.clone(),
            Self::Layouts(layouts) => *layouts = layouts.clone(),
            Self::Types(types) => *types = types.clone(),
            Self::Scalars(scalars) => {
                rehome_cloned_vec(&mut scalars.float_meaning_projections);
                rehome_cloned_vec(&mut scalars.float_meaning_equalities);
                rehome_cloned_vec(&mut scalars.scalar_predicate_definitions);
                scalars.folded_constants = scalars.folded_constants.clone();
            }
        }
    }
}

impl TerminalModule {
    /// Trims excess vector capacity inside every machine without sealing slabs yet.
    pub fn compact_machine_vecs(&mut self) {
        trim_vec_mode(&mut self.machines, false);
    }

    /// Re-homes one Stage 05a lowered wave onto exact-fit coordinator pages
    /// while leaving every `SlabRange` unsealed so Stage 05b mutates in place
    /// with zero detach copies.
    pub fn compact_stage05a_wave(machines: &mut [crate::TerminalMachine]) {
        if machines.is_empty() {
            return;
        }
        for machine in machines.iter_mut() {
            if let Some(blocks) = machine.blocks.building_mut() {
                for block in blocks {
                    block.operations.rehome_unique();
                    block.parameters.rehome_unique();
                    block.structural_parameters.rehome_unique();
                }
            }
            machine.blocks.rehome_unique();
            machine.structural_places.rehome_unique();
            machine.call_formations.rehome_unique();
            machine.block_entry_claims.rehome_unique();
            machine.loan_completions.rehome_unique();
            machine.content_identity_reshuffles.rehome_unique();
            machine.content_partition_compositions.rehome_unique();
        }
    }

    /// Pack one contiguous slice of machines into dedicated wave slabs so
    /// worker-allocated vectors are consolidated immediately and can be
    /// released per wave during Format 332 streaming publication.
    pub fn pack_machines_slice(machines: &mut [crate::TerminalMachine]) {
        if machines.is_empty() {
            return;
        }
        let mut dedup = WaveDedup::new();
        for machine in machines.iter_mut() {
            compact_machine_inner_vecs(machine, &mut dedup, true);
        }
        pack_slab_items(
            machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .flat_map(|block| &mut block.operations)
                .filter_map(|operation| match &mut operation.result {
                    crate::OperationResult::Structural(item) => Some(item),
                    crate::OperationResult::Unit | crate::OperationResult::Scalar(_) => None,
                }),
        );
        pack_slab_items(
            machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .filter_map(|block| match &mut block.terminator {
                    crate::Terminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => Some([when_true, when_false]),
                    crate::Terminator::EliminateEmpty { .. }
                    | crate::Terminator::InvokeNoNormal { .. }
                    | crate::Terminator::ExternalCompletion { .. }
                    | crate::Terminator::Jump { .. }
                    | crate::Terminator::StructuralCase { .. }
                    | crate::Terminator::Return { .. }
                    | crate::Terminator::ReturnUnit { .. }
                    | crate::Terminator::ReturnStructural { .. }
                    | crate::Terminator::Crash { .. }
                    | crate::Terminator::PrivilegeExit { .. } => None,
                })
                .flatten(),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .map(|block: &mut Block| &mut block.operations),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .map(|block| &mut block.parameters),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .map(|block| &mut block.structural_parameters),
        );
        ModuleSlab::pack(machines.iter_mut().map(|machine| &mut machine.blocks));
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.structural_places),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.call_formations),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.block_entry_claims),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.loan_completions),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.content_identity_reshuffles),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.content_partition_compositions),
        );
        pack_slab_options(
            machines
                .iter_mut()
                .map(|machine| &mut machine.contract.closed_reach_application),
        );
        pack_slab_options(
            machines
                .iter_mut()
                .map(|machine| &mut machine.contract.selected_application),
        );
    }

    /// Re-homes module-level declaration tables onto fresh coordinator pages so
    /// Stage 05a/05b worker and scratch allocator pages can be purged back to the OS.
    pub fn rehome_declarations(&mut self) {
        self.rehome_declarations_with(|tasks| {
            for task in tasks {
                task.run();
            }
        });
    }

    /// Re-homes the 7 independent declaration sub-structs using `run_tasks`
    /// (for example parallel execution on `worker_budget`).
    pub fn rehome_declarations_with<'a>(
        &'a mut self,
        run_tasks: impl FnOnce([DeclarationRehomeTask<'a>; 7]),
    ) {
        let tasks = [
            DeclarationRehomeTask::Access(&mut self.access),
            DeclarationRehomeTask::Execution(&mut self.execution),
            DeclarationRehomeTask::Proofs(&mut self.proofs),
            DeclarationRehomeTask::Interfaces(&mut self.interfaces),
            DeclarationRehomeTask::Layouts(&mut self.layouts),
            DeclarationRehomeTask::Types(&mut self.types),
            DeclarationRehomeTask::Scalars(&mut self.scalars),
        ];
        run_tasks(tasks);
    }

    /// Re-homes Stage 05a immutable ranking witnesses and module declarations onto
    /// coordinator pages before Stage 05b begins so Stage 04/05a scratch pages can
    /// be returned to the OS ahead of storage analysis.
    pub fn rehome_stage05a_immutable(&mut self) {
        for machine in &mut self.machines {
            rehome_cloned_option(&mut machine.ranked_scc);
        }
        self.rehome_declarations();
    }

    /// Pack machine columns in disjoint `wave_size` slices using the caller's
    /// wave runner (for example parallel `par_chunks_mut` on `worker_budget`),
    /// trim the machine vector, and optionally re-home module declarations using
    /// `run_declarations`.
    pub fn pack_machine_columns_in_waves_with_rehome<'a>(
        &'a mut self,
        wave_size: usize,
        rehome_declarations: bool,
        run_waves: impl FnOnce(&mut [crate::TerminalMachine], usize, fn(&mut [crate::TerminalMachine])),
        run_declarations: impl FnOnce([DeclarationRehomeTask<'a>; 7]),
    ) {
        let chunk = wave_size.max(1);
        run_waves(&mut self.machines, chunk, Self::pack_machines_slice);
        trim_vec(&mut self.machines);
        if rehome_declarations {
            self.rehome_declarations_with(run_declarations);
        }
    }

    /// Pack machine columns in disjoint `wave_size` slices using the caller's
    /// wave runner (for example parallel `par_chunks_mut` on `worker_budget`),
    /// then trim the machine vector and re-home module declarations once.
    pub fn pack_machine_columns_in_waves_with(
        &mut self,
        wave_size: usize,
        run: impl FnOnce(&mut [crate::TerminalMachine], usize, fn(&mut [crate::TerminalMachine])),
    ) {
        self.pack_machine_columns_in_waves_with_rehome(wave_size, true, run, |tasks| {
            for task in tasks {
                task.run();
            }
        });
    }

    pub fn pack_machine_columns_in_waves(&mut self, wave_size: usize) {
        self.pack_machine_columns_in_waves_with(wave_size, |machines, chunk, pack_slice| {
            for wave in machines.chunks_mut(chunk) {
                pack_slice(wave);
            }
        });
    }

    /// Re-packs only wave slices containing at least one detached `Building`
    /// range (such as waves touched by Stage 06 `apply_closure`) so untouched
    /// sealed waves stay zero-cost while mutated waves release old pinned slabs.
    pub fn pack_mutated_machine_waves(&mut self, wave_size: usize) {
        let chunk = wave_size.max(1);
        for wave in self.machines.chunks_mut(chunk) {
            let needs_repack = wave.iter().any(|machine| {
                machine.blocks.is_building_non_empty()
                    || machine.structural_places.is_building_non_empty()
                    || machine.call_formations.is_building_non_empty()
                    || machine.block_entry_claims.is_building_non_empty()
                    || machine.loan_completions.is_building_non_empty()
                    || machine.content_identity_reshuffles.is_building_non_empty()
                    || machine
                        .content_partition_compositions
                        .is_building_non_empty()
                    || machine
                        .contract
                        .closed_reach_application
                        .0
                        .as_ref()
                        .is_some_and(SlabItem::is_building)
                    || machine
                        .contract
                        .selected_application
                        .0
                        .as_ref()
                        .is_some_and(SlabItem::is_building)
                    || machine.blocks.iter().any(|block| {
                        block.operations.is_building_non_empty()
                            || block.parameters.is_building_non_empty()
                            || block.structural_parameters.is_building_non_empty()
                    })
            });
            if needs_repack {
                Self::pack_machines_slice(wave);
            }
        }
    }

    /// Freeze block children before moving the blocks themselves. Machine,
    /// block and operation IDs remain local to their original owner.
    pub fn pack_machine_columns(&mut self) {
        self.pack_machine_columns_in_waves(256);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_handle_and_ir_sizes_stay_bounded() {
        assert_eq!(std::mem::size_of::<ThinList<u64>>(), 8);
        assert_eq!(std::mem::size_of::<SlabRange<u64>>(), 16);
        assert_eq!(std::mem::size_of::<SlabItem<u64>>(), 16);
        assert_eq!(std::mem::size_of::<SlabOption<u64>>(), 16);
        assert_eq!(std::mem::size_of::<crate::StructuralArgument>(), 24);
        assert_eq!(std::mem::size_of::<crate::SuccessorEdge>(), 56);
        assert!(
            std::mem::size_of::<crate::Terminator>() <= 96,
            "Terminator grew to {}",
            std::mem::size_of::<crate::Terminator>()
        );
        assert!(
            std::mem::size_of::<crate::Block>() <= 192,
            "Block grew to {}",
            std::mem::size_of::<crate::Block>()
        );
        assert!(
            std::mem::size_of::<crate::OperationKind>() <= 104,
            "OperationKind grew to {}",
            std::mem::size_of::<crate::OperationKind>()
        );
        assert!(
            std::mem::size_of::<crate::Operation>() <= 176,
            "Operation grew to {}",
            std::mem::size_of::<crate::Operation>()
        );
        assert!(
            std::mem::size_of::<crate::StructuralOperationResult>() <= 64,
            "StructuralOperationResult grew to {}",
            std::mem::size_of::<crate::StructuralOperationResult>()
        );
        assert!(
            std::mem::size_of::<crate::StructuralParameterDeclaration>() <= 48,
            "StructuralParameterDeclaration grew to {}",
            std::mem::size_of::<crate::StructuralParameterDeclaration>()
        );
    }

    #[test]
    fn sharing_and_edits_preserve_empty_and_adjacent_ranges() {
        let mut ranges = [vec![10, 11].into(), SlabRange::default(), vec![12].into()];
        ModuleSlab::pack(ranges.iter_mut());
        let snapshot = ranges.clone();
        assert_eq!(ranges[0].as_slice(), &[10, 11]);
        assert!(ranges[1].is_empty());
        assert_eq!(ranges[2].as_slice(), &[12]);

        ranges[0].push(99);
        assert_eq!(ranges[0].as_slice(), &[10, 11, 99]);
        assert_eq!(snapshot[0].as_slice(), &[10, 11]);
        assert_eq!(ranges[2].as_slice(), &[12]);
    }

    #[test]
    fn pack_machine_columns_in_waves_with_matches_serial_packing() {
        use semantic_vocabulary::{BlockId, ContractId, EdgeId, MachineId, OperationId};

        let build_module = || {
            let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
            for ordinal in 1u64..=5 {
                let mut block = crate::Block::plain(
                    BlockId::new(1).unwrap(),
                    Vec::new(),
                    crate::Terminator::ReturnUnit {
                        edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new().into(),
                    },
                );
                if ordinal > 1 {
                    block.operations.push(crate::Operation::unsuspended(
                        OperationId::new(1).unwrap(),
                        crate::OperationResult::Unit,
                        crate::OperationKind::CallUnit {
                            callee: MachineId::new(ordinal - 1).unwrap(),
                            arguments: Vec::new().into(),
                            erased_arguments: Vec::new().into(),
                            erased_proof_arguments: Vec::new().into(),
                            structural_arguments: Vec::new().into(),
                            claim_transfers: Vec::new().into(),
                            requirement_obligations: Vec::new().into(),
                            crash_continuations: Vec::new().into(),
                        },
                    ));
                }
                module.machines.push(crate::TerminalMachine {
                    assembly_target_requirement: crate::RegisterTargetApplicability::Any,
                    assembly_verbatim: false,
                    id: MachineId::new(ordinal).unwrap(),
                    attachment: None,
                    ranked_scc: None,
                    structural_places: Default::default(),
                    block_entry_claims: Default::default(),
                    call_formations: Default::default(),
                    loan_completions: Default::default(),
                    content_identity_reshuffles: Default::default(),
                    content_partition_compositions: Default::default(),
                    entry: BlockId::new(1).unwrap(),
                    blocks: vec![block].into(),
                    contract: crate::MachineContract::empty(ContractId::new(ordinal).unwrap()),
                });
            }
            module
        };

        let mut serial = build_module();
        let mut custom = build_module();
        let mut wave_sizes = Vec::new();
        serial.pack_machine_columns_in_waves(2);
        custom.pack_machine_columns_in_waves_with(2, |machines, chunk, pack_slice| {
            for wave in machines.chunks_mut(chunk).rev() {
                wave_sizes.push(wave.len());
                pack_slice(wave);
            }
        });
        assert_eq!(wave_sizes, vec![1, 2, 2]);
        assert_eq!(serial, custom);
        for machine in &custom.machines {
            assert!(!machine.blocks.is_building_non_empty());
            for block in &machine.blocks {
                assert!(!block.operations.is_building_non_empty());
            }
        }
    }
}
