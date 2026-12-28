//! Dense physical view and unit IDs, in ascending allocation order.
use crate::RegisterUnitId;
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, Not};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RegisterMask([u64; 4]);

impl RegisterMask {
    pub const CAPACITY: usize = 4 * u64::BITS as usize;
    pub const EMPTY: Self = Self([0; 4]);
    pub const ALL: Self = Self([u64::MAX; 4]);

    pub const fn from_low(low: u64) -> Self {
        Self([low, 0, 0, 0])
    }

    #[inline]
    pub fn bit(index: usize) -> Self {
        let mut mask = Self::EMPTY;
        mask.set(index);
        mask
    }

    #[inline]
    pub fn set(&mut self, index: usize) {
        self.0[index / 64] |= 1u64 << (index % 64);
    }

    // A class can extend beyond the inline candidates, for example when
    // looking up the next view in a consecutive tuple on a larger model.
    #[inline]
    pub fn contains(self, index: usize) -> bool {
        index < Self::CAPACITY && self.0[index / 64] & (1u64 << (index % 64)) != 0
    }

    #[inline]
    pub fn intersects(self, other: Self) -> bool {
        self & other != Self::EMPTY
    }

    #[inline]
    pub fn count_ones(self) -> u32 {
        self.0.iter().map(|word| word.count_ones()).sum()
    }

    #[inline]
    pub fn is_power_of_two(self) -> bool {
        self.count_ones() == 1
    }

    #[inline]
    pub fn trailing_zeros(self) -> u32 {
        self.iter_ones()
            .next()
            .map_or(Self::CAPACITY as u32, u32::from)
    }

    #[inline]
    pub fn highest_index(self) -> u16 {
        let index = self
            .0
            .iter()
            .rposition(|&word| word != 0)
            .expect("nonempty register mask");
        (index * 64 + self.0[index].ilog2() as usize) as u16
    }

    #[inline]
    pub fn iter_ones(self) -> impl Iterator<Item = u16> {
        self.0
            .into_iter()
            .enumerate()
            .flat_map(|(word_index, mut word)| {
                std::iter::from_fn(move || {
                    if word == 0 {
                        return None;
                    }
                    let index = word_index as u16 * 64 + word.trailing_zeros() as u16;
                    word &= word - 1;
                    Some(index)
                })
            })
    }
}

impl BitAnd for RegisterMask {
    type Output = Self;
    #[inline]
    fn bitand(self, other: Self) -> Self {
        Self(std::array::from_fn(|index| self.0[index] & other.0[index]))
    }
}

impl BitOr for RegisterMask {
    type Output = Self;
    #[inline]
    fn bitor(self, other: Self) -> Self {
        Self(std::array::from_fn(|index| self.0[index] | other.0[index]))
    }
}

impl BitOrAssign for RegisterMask {
    #[inline]
    fn bitor_assign(&mut self, other: Self) {
        *self = *self | other;
    }
}

impl BitAndAssign for RegisterMask {
    #[inline]
    fn bitand_assign(&mut self, other: Self) {
        *self = *self & other;
    }
}

impl Not for RegisterMask {
    type Output = Self;
    #[inline]
    fn not(self) -> Self {
        Self(std::array::from_fn(|index| !self.0[index]))
    }
}

/// Exact unit sets for analyses that also handle models beyond the inline range.
#[derive(Debug, Clone, Default)]
pub struct UnitBitSet {
    inline: RegisterMask,
    overflow: Vec<u64>,
}

impl UnitBitSet {
    pub fn from_units(units: &[RegisterUnitId]) -> Self {
        let mut set = Self::default();
        set.extend_slice(units);
        set
    }

    pub fn inline(&self) -> RegisterMask {
        self.inline
    }

    pub fn has_high_units(&self) -> bool {
        self.overflow.iter().any(|&word| word != 0)
    }

    pub fn remove(&mut self, unit: RegisterUnitId) {
        let index = usize::from(unit.0);
        if index < RegisterMask::CAPACITY {
            self.inline &= !RegisterMask::bit(index);
        } else if let Some(word) = self.overflow.get_mut((index - RegisterMask::CAPACITY) / 64) {
            *word &= !(1u64 << (index % 64));
        }
    }

    pub fn insert(&mut self, unit: RegisterUnitId) {
        let index = usize::from(unit.0);
        if index < RegisterMask::CAPACITY {
            self.inline.set(index);
        } else {
            let word = (index - RegisterMask::CAPACITY) / 64;
            if self.overflow.len() <= word {
                self.overflow.resize(word + 1, 0);
            }
            self.overflow[word] |= 1u64 << (index % 64);
        }
    }

    pub fn contains(&self, unit: RegisterUnitId) -> bool {
        let index = usize::from(unit.0);
        if index < RegisterMask::CAPACITY {
            self.inline.contains(index)
        } else {
            self.overflow
                .get((index - RegisterMask::CAPACITY) / 64)
                .is_some_and(|word| word & (1u64 << (index % 64)) != 0)
        }
    }

    pub fn extend_slice(&mut self, units: &[RegisterUnitId]) {
        for &unit in units {
            self.insert(unit);
        }
    }

    pub fn union_with(&mut self, other: &Self) {
        self.inline |= other.inline;
        if other.overflow.len() > self.overflow.len() {
            self.overflow.resize(other.overflow.len(), 0);
        }
        for (word, &additional) in self.overflow.iter_mut().zip(&other.overflow) {
            *word |= additional;
        }
    }

    pub fn subtract(&mut self, other: &Self) {
        self.inline &= !other.inline;
        for (word, &excluded) in self.overflow.iter_mut().zip(&other.overflow) {
            *word &= !excluded;
        }
    }

    pub fn is_disjoint(&self, other: &Self) -> bool {
        !self.inline.intersects(other.inline)
            && self
                .overflow
                .iter()
                .zip(&other.overflow)
                .all(|(left, right)| left & right == 0)
    }

    pub fn to_sorted_vec(&self) -> Vec<RegisterUnitId> {
        let count = self.inline.count_ones()
            + self
                .overflow
                .iter()
                .map(|word| word.count_ones())
                .sum::<u32>();
        let mut units = Vec::with_capacity(count as usize);
        units.extend(self.inline.iter_ones().map(RegisterUnitId));
        for (word_index, &word) in self.overflow.iter().enumerate() {
            let mut bits = word;
            let base = RegisterMask::CAPACITY + word_index * 64;
            while bits != 0 {
                units.push(RegisterUnitId(
                    (base + bits.trailing_zeros() as usize) as u16,
                ));
                bits &= bits - 1;
            }
        }
        units
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn complement_preserves_all_four_view_words() {
        let mut used = RegisterMask::EMPTY;
        for index in [0, 63, 64, 127, 128, 191, 192, 255] {
            used.set(index);
        }
        let available = !used;
        assert_eq!(available.count_ones(), 248);
        assert_eq!(used & available, RegisterMask::EMPTY);
        assert_eq!(used | available, RegisterMask::ALL);
        assert_eq!(!available, used);
    }

    #[test]
    fn boundary_permutations_allocate_only_for_overflow() {
        assert_eq!(std::mem::size_of::<RegisterMask>(), 32);
        let mut indices = [63, 64, 65, 127, 128, 129, 163, 164, 169, 255, 256, 257];
        for _ in 0..indices.len() {
            indices.rotate_left(1);
            let mut set = UnitBitSet::default();
            let mut expected = Vec::new();
            for unit in indices.map(RegisterUnitId) {
                set.insert(unit);
                set.insert(unit);
                expected.push(unit);
                expected.sort_unstable();
                assert_eq!(set.to_sorted_vec(), expected);
                assert_eq!(
                    set.overflow.capacity() == 0,
                    expected.last().unwrap().0 < 256
                );
                assert_eq!(set.inline().contains(usize::from(unit.0)), unit.0 < 256);
            }
            for unit in indices.map(RegisterUnitId) {
                set.remove(unit);
                expected.retain(|&other| other != unit);
                assert_eq!(set.to_sorted_vec(), expected);
            }
        }
    }

    #[test]
    fn inline_and_overflow_units_remain_distinct_and_ordered() {
        let mut units = UnitBitSet::default();
        for index in [255, 127, 0, 128, 161] {
            units.insert(RegisterUnitId(index));
        }
        assert_eq!(units.overflow.capacity(), 0);
        assert_eq!(units.inline.trailing_zeros(), 0);
        assert_eq!(units.inline.highest_index(), 255);
        assert!(!RegisterMask::ALL.contains(256));
        assert_eq!(RegisterMask::bit(127).highest_index(), 127);
        assert_eq!((!units.inline).count_ones(), 251);
        let mut other = UnitBitSet::default();
        other.extend_slice(&[RegisterUnitId(256), RegisterUnitId(u16::MAX)]);
        assert!(units.is_disjoint(&other));
        units.union_with(&other);
        assert_eq!(
            units.to_sorted_vec(),
            [0, 127, 128, 161, 255, 256, u16::MAX].map(RegisterUnitId)
        );
        other.insert(RegisterUnitId(128));
        units.subtract(&other);
        assert_eq!(
            units.to_sorted_vec(),
            [0, 127, 161, 255].map(RegisterUnitId)
        );
    }
}
