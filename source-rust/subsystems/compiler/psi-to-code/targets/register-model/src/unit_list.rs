// `RegisterUnitList`: a 4-byte `Copy` handle to an interned sequence of
// register units.
//
// Selected instructions, machine effects and post-allocation rows all name the
// same few unit sequences, over a million times in a large build. Each distinct
// sequence is stored once for the life of the process, so a row holds a handle
// instead of its own list, copying a row copies no list and releasing it frees
// none. Equal handles mean equal sequences, in order.
//
// The first `STATIC_SLOT_COUNT` sequences are read without a lock. Later ones
// are read through an `RwLock`.

use crate::RegisterUnitId;
use std::cell::RefCell;
use std::fmt;
use std::ops::Deref;
use std::sync::{OnceLock, RwLock};

const STATIC_SLOT_COUNT: usize = 8192;
const RECENT_ENTRY_COUNT: usize = 512;

// Slot 0 is reserved for `RegisterUnitList::EMPTY` (no array lookup needed).
static STATIC_SLOTS: [OnceLock<&'static [RegisterUnitId]>; STATIC_SLOT_COUNT] =
    [const { OnceLock::new() }; STATIC_SLOT_COUNT];

struct UnitListInterner {
    slices: Vec<&'static [RegisterUnitId]>,
    buckets: Vec<u32>, // Open-addressed table storing `slot_id` (0 marks empty).
}

impl UnitListInterner {
    fn new() -> Self {
        Self {
            slices: vec![&[]],
            buckets: vec![0; 64],
        }
    }

    fn hash_slice(units: &[RegisterUnitId]) -> u64 {
        let mut state: u64 = 0xcbf2_9ce4_8422_2325 ^ (units.len() as u64);
        for unit in units {
            state ^= unit.0 as u64;
            state = state.wrapping_mul(0x0100_0000_01b3);
        }
        state ^ (state >> 32)
    }

    fn grow_buckets(&mut self) {
        let next_len = self.buckets.len() * 2;
        let mask = next_len - 1;
        let mut next_buckets = vec![0u32; next_len];
        for (slot_index, &slice) in self.slices.iter().enumerate().skip(1) {
            let mut bucket = (Self::hash_slice(slice) as usize) & mask;
            while next_buckets[bucket] != 0 {
                bucket = (bucket + 1) & mask;
            }
            next_buckets[bucket] = slot_index as u32;
        }
        self.buckets = next_buckets;
    }

    /// The handle of `units`, or the empty bucket where it belongs.
    fn find(&self, units: &[RegisterUnitId], hash: u64) -> Result<RegisterUnitList, usize> {
        let mask = self.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        loop {
            let existing = self.buckets[bucket];
            if existing == 0 {
                return Err(bucket);
            }
            if self.slices[existing as usize] == units {
                return Ok(RegisterUnitList(existing));
            }
            bucket = (bucket + 1) & mask;
        }
    }

    fn intern(&mut self, units: &[RegisterUnitId]) -> RegisterUnitList {
        let hash = Self::hash_slice(units);
        // Another thread may have added `units` since the caller's shared lookup.
        let mut bucket = match self.find(units, hash) {
            Ok(existing) => return existing,
            Err(bucket) => bucket,
        };

        if (self.slices.len() + 1) * 4 > self.buckets.len() * 3 {
            self.grow_buckets();
            let grown_mask = self.buckets.len() - 1;
            bucket = (hash as usize) & grown_mask;
            while self.buckets[bucket] != 0 {
                bucket = (bucket + 1) & grown_mask;
            }
        }

        let slot_id = u32::try_from(self.slices.len())
            .expect("register unit list interner exceeded u32 capacity");
        let leaked: &'static [RegisterUnitId] = Box::leak(units.to_vec().into_boxed_slice());
        self.slices.push(leaked);
        self.buckets[bucket] = slot_id;
        if let Some(static_slot) = STATIC_SLOTS.get(slot_id as usize) {
            let _ = static_slot.set(leaked);
        }
        RegisterUnitList(slot_id)
    }

    fn slice(&self, id: u32) -> &'static [RegisterUnitId] {
        self.slices[id as usize]
    }
}

static INTERNER: OnceLock<RwLock<UnitListInterner>> = OnceLock::new();

fn interner() -> &'static RwLock<UnitListInterner> {
    INTERNER.get_or_init(|| RwLock::new(UnitListInterner::new()))
}

thread_local! {
    static RECENT_UNIT_LISTS: RefCell<[RegisterUnitList; RECENT_ENTRY_COUNT]> =
        const { RefCell::new([RegisterUnitList::EMPTY; RECENT_ENTRY_COUNT]) };
}

#[inline]
fn recent_slot(units: &[RegisterUnitId]) -> usize {
    let first = units[0].0 as usize;
    let last = units[units.len() - 1].0 as usize;
    (units.len().wrapping_mul(31) ^ first.wrapping_mul(17) ^ last) & (RECENT_ENTRY_COUNT - 1)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct RegisterUnitList(u32);

const _: () = assert!(std::mem::size_of::<RegisterUnitList>() == 4);

impl RegisterUnitList {
    pub const EMPTY: Self = Self(0);

    #[inline]
    pub const fn new() -> Self {
        Self::EMPTY
    }

    /// A number equal for equal lists within one process. It depends on
    /// interning order, so it must never reach an output or a digest.
    #[inline]
    pub const fn index(self) -> u32 {
        self.0
    }

    /// Interns the units in ascending order without duplicates.
    pub fn from_sorted_dedup(units: impl IntoIterator<Item = RegisterUnitId>) -> Self {
        let mut inline = [RegisterUnitId(0); 16];
        let mut length = 0usize;
        let mut spilled: Vec<RegisterUnitId> = Vec::new();
        for unit in units {
            if spilled.is_empty() && length < inline.len() {
                inline[length] = unit;
                length += 1;
            } else {
                if spilled.is_empty() {
                    spilled.extend_from_slice(&inline);
                }
                spilled.push(unit);
            }
        }
        let units = if spilled.is_empty() {
            &mut inline[..length]
        } else {
            spilled.as_mut_slice()
        };
        if !units.is_sorted() {
            units.sort_unstable();
        }
        let mut kept = 0usize;
        for position in 0..units.len() {
            if kept == 0 || units[position] != units[kept - 1] {
                units[kept] = units[position];
                kept += 1;
            }
        }
        Self::from_slice(&units[..kept])
    }

    #[inline]
    pub fn from_slice(units: &[RegisterUnitId]) -> Self {
        if units.is_empty() {
            return Self::EMPTY;
        }
        let slot = recent_slot(units);
        let hit = RECENT_UNIT_LISTS.with(|table| {
            let candidate = table.borrow()[slot];
            (candidate != Self::EMPTY && candidate.as_slice() == units).then_some(candidate)
        });
        if let Some(existing) = hit {
            return existing;
        }
        let known = interner()
            .read()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .find(units, UnitListInterner::hash_slice(units));
        let interned = known.unwrap_or_else(|_| {
            interner()
                .write()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .intern(units)
        });
        RECENT_UNIT_LISTS.with(|table| {
            table.borrow_mut()[slot] = interned;
        });
        interned
    }

    #[inline]
    pub fn as_slice(self) -> &'static [RegisterUnitId] {
        if self.0 == 0 {
            return &[];
        }
        if let Some(static_slot) = STATIC_SLOTS.get(self.0 as usize)
            && let Some(slice) = static_slot.get()
        {
            return slice;
        }
        interner()
            .read()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .slice(self.0)
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub fn len(self) -> usize {
        self.as_slice().len()
    }

    #[inline]
    pub fn iter(self) -> std::slice::Iter<'static, RegisterUnitId> {
        self.as_slice().iter()
    }

    #[inline]
    pub fn contains(self, unit: &RegisterUnitId) -> bool {
        self.as_slice().contains(unit)
    }

    #[inline]
    pub fn to_vec(self) -> Vec<RegisterUnitId> {
        self.as_slice().to_vec()
    }

    #[inline]
    pub fn clear(&mut self) {
        *self = Self::EMPTY;
    }

    pub fn push(&mut self, unit: RegisterUnitId) {
        let mut owned = self.to_vec();
        owned.push(unit);
        *self = Self::from_slice(&owned);
    }

    pub fn extend(&mut self, extra: impl IntoIterator<Item = RegisterUnitId>) {
        let mut iter = extra.into_iter().peekable();
        if iter.peek().is_none() {
            return;
        }
        let mut owned = self.to_vec();
        owned.extend(iter);
        *self = Self::from_slice(&owned);
    }

    pub fn retain(&mut self, mut predicate: impl FnMut(&RegisterUnitId) -> bool) {
        let slice = self.as_slice();
        if slice.is_empty() {
            return;
        }
        let mut owned = slice.to_vec();
        let before_len = owned.len();
        owned.retain(|unit| predicate(unit));
        if owned.len() != before_len {
            *self = Self::from_slice(&owned);
        }
    }
}

impl Default for RegisterUnitList {
    #[inline]
    fn default() -> Self {
        Self::EMPTY
    }
}

impl Deref for RegisterUnitList {
    type Target = [RegisterUnitId];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl AsRef<[RegisterUnitId]> for RegisterUnitList {
    #[inline]
    fn as_ref(&self) -> &[RegisterUnitId] {
        self.as_slice()
    }
}

impl fmt::Debug for RegisterUnitList {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_slice().fmt(formatter)
    }
}

impl From<Vec<RegisterUnitId>> for RegisterUnitList {
    #[inline]
    fn from(units: Vec<RegisterUnitId>) -> Self {
        Self::from_slice(&units)
    }
}

impl From<&Vec<RegisterUnitId>> for RegisterUnitList {
    #[inline]
    fn from(units: &Vec<RegisterUnitId>) -> Self {
        Self::from_slice(units.as_slice())
    }
}

impl From<&[RegisterUnitId]> for RegisterUnitList {
    #[inline]
    fn from(units: &[RegisterUnitId]) -> Self {
        Self::from_slice(units)
    }
}

impl<const COUNT: usize> From<[RegisterUnitId; COUNT]> for RegisterUnitList {
    #[inline]
    fn from(units: [RegisterUnitId; COUNT]) -> Self {
        Self::from_slice(&units)
    }
}

impl FromIterator<RegisterUnitId> for RegisterUnitList {
    fn from_iter<I: IntoIterator<Item = RegisterUnitId>>(iter: I) -> Self {
        let collected: Vec<RegisterUnitId> = iter.into_iter().collect();
        Self::from_slice(&collected)
    }
}

impl IntoIterator for RegisterUnitList {
    type Item = RegisterUnitId;
    type IntoIter = std::iter::Copied<std::slice::Iter<'static, RegisterUnitId>>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter().copied()
    }
}

impl<'a> IntoIterator for &'a RegisterUnitList {
    type Item = &'a RegisterUnitId;
    type IntoIter = std::slice::Iter<'a, RegisterUnitId>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl PartialEq<[RegisterUnitId]> for RegisterUnitList {
    #[inline]
    fn eq(&self, other: &[RegisterUnitId]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[RegisterUnitId]> for RegisterUnitList {
    #[inline]
    fn eq(&self, other: &&[RegisterUnitId]) -> bool {
        self.as_slice() == *other
    }
}

impl<const COUNT: usize> PartialEq<[RegisterUnitId; COUNT]> for RegisterUnitList {
    #[inline]
    fn eq(&self, other: &[RegisterUnitId; COUNT]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<Vec<RegisterUnitId>> for RegisterUnitList {
    #[inline]
    fn eq(&self, other: &Vec<RegisterUnitId>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<RegisterUnitList> for Vec<RegisterUnitId> {
    #[inline]
    fn eq(&self, other: &RegisterUnitList) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<RegisterUnitList> for &[RegisterUnitId] {
    #[inline]
    fn eq(&self, other: &RegisterUnitList) -> bool {
        *self == other.as_slice()
    }
}

impl PartialEq<RegisterUnitList> for [RegisterUnitId] {
    #[inline]
    fn eq(&self, other: &RegisterUnitList) -> bool {
        self == other.as_slice()
    }
}

impl PartialOrd for RegisterUnitList {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RegisterUnitList {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if self.0 == other.0 {
            std::cmp::Ordering::Equal
        } else {
            self.as_slice().cmp(other.as_slice())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{RegisterUnitId, RegisterUnitList, STATIC_SLOT_COUNT};

    fn units(range: std::ops::Range<u16>) -> Vec<RegisterUnitId> {
        range.map(RegisterUnitId).collect()
    }

    #[test]
    fn equal_sequences_share_a_handle_and_order_is_kept() {
        let ascending = RegisterUnitList::from_slice(&units(0..18));
        assert_eq!(ascending.as_slice(), units(0..18));
        assert_eq!(ascending, RegisterUnitList::from(units(0..18)));
        let descending: RegisterUnitList = (0u16..18).rev().map(RegisterUnitId).collect();
        assert_ne!(ascending, descending);
        assert_eq!(descending[0], RegisterUnitId(17));
        assert_eq!(RegisterUnitList::from_slice(&[]), RegisterUnitList::EMPTY);
    }

    #[test]
    fn sorted_dedup_covers_inline_and_spilled_inputs() {
        let raw = |list: &[u16]| list.iter().copied().map(RegisterUnitId).collect::<Vec<_>>();
        for (input, expected) in [
            (raw(&[]), raw(&[])),
            (raw(&[4]), raw(&[4])),
            (raw(&[5, 1, 5, 3, 1]), raw(&[1, 3, 5])),
            (raw(&[2; 16]), raw(&[2])),
            (raw(&[2; 17]), raw(&[2])),
        ] {
            assert_eq!(RegisterUnitList::from_sorted_dedup(input), expected);
        }
        let many = (0u16..20).rev().chain(0..5).map(RegisterUnitId);
        assert_eq!(RegisterUnitList::from_sorted_dedup(many), units(0..20));
    }

    #[test]
    fn lists_past_the_lock_free_slots_stay_readable() {
        let pairs = || {
            (0..STATIC_SLOT_COUNT as u32 + 64).map(|index| {
                [index / 256, 1000 + index % 256].map(|unit| RegisterUnitId(unit as u16))
            })
        };
        let lists: Vec<_> = pairs().map(RegisterUnitList::from).collect();
        for (list, pair) in lists.iter().zip(pairs()) {
            assert_eq!(*list, pair);
            assert_eq!(*list, RegisterUnitList::from(pair));
        }
    }
}
