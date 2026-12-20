//! Dense physical view and unit IDs, in ascending allocation order.
use register_model::RegisterUnitId;
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, Not};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct RegisterMask([u128; 2]);

impl RegisterMask {
    pub(crate) const CAPACITY: usize = 2 * u128::BITS as usize;
    pub(crate) const EMPTY: Self = Self([0; 2]);
    pub(crate) const ALL: Self = Self([u128::MAX; 2]);

    // Selected block summaries supply the low word and flag any higher IDs.
    pub(crate) const fn from_low(low: u128) -> Self {
        Self([low, 0])
    }

    #[inline]
    pub(crate) fn bit(index: usize) -> Self {
        let mut mask = Self::EMPTY;
        mask.set(index);
        mask
    }

    #[inline]
    pub(crate) fn set(&mut self, index: usize) {
        self.0[index / 128] |= 1u128 << (index % 128);
    }

    // A class can extend beyond the inline candidates, for example when
    // looking up the next view in a consecutive tuple on a larger model.
    #[inline]
    pub(crate) fn contains(self, index: usize) -> bool {
        index < Self::CAPACITY && self.0[index / 128] & (1u128 << (index % 128)) != 0
    }

    #[inline]
    pub(crate) fn intersects(self, other: Self) -> bool {
        self & other != Self::EMPTY
    }

    #[inline]
    pub(crate) fn count_ones(self) -> u32 {
        self.0[0].count_ones() + self.0[1].count_ones()
    }

    #[inline]
    pub(crate) fn is_power_of_two(self) -> bool {
        self.count_ones() == 1
    }

    #[inline]
    pub(crate) fn trailing_zeros(self) -> u32 {
        if self.0[0] != 0 {
            self.0[0].trailing_zeros()
        } else {
            u128::BITS + self.0[1].trailing_zeros()
        }
    }

    #[inline]
    pub(crate) fn highest_index(self) -> u16 {
        if self.0[1] != 0 {
            (u128::BITS + self.0[1].ilog2()) as u16
        } else {
            self.0[0].ilog2() as u16
        }
    }

    #[inline]
    pub(crate) fn iter_ones(self) -> impl Iterator<Item = u16> {
        self.0
            .into_iter()
            .enumerate()
            .flat_map(|(word_index, mut word)| {
                std::iter::from_fn(move || {
                    if word == 0 {
                        return None;
                    }
                    let index = word_index as u16 * 128 + word.trailing_zeros() as u16;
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
        Self([self.0[0] & other.0[0], self.0[1] & other.0[1]])
    }
}

impl BitOr for RegisterMask {
    type Output = Self;
    #[inline]
    fn bitor(self, other: Self) -> Self {
        Self([self.0[0] | other.0[0], self.0[1] | other.0[1]])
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
        Self([!self.0[0], !self.0[1]])
    }
}

/// Exact unit sets for analyses that also handle models beyond the inline range.
#[derive(Debug, Clone, Default)]
pub(crate) struct UnitBitSet {
    inline: RegisterMask,
    overflow: Vec<u64>,
}

impl UnitBitSet {
    pub(crate) fn intersects_low(&self, low: u128) -> bool {
        self.inline.0[0] & low != 0
    }

    pub(crate) fn has_high_units(&self) -> bool {
        self.inline.0[1] != 0 || self.overflow.iter().any(|&word| word != 0)
    }

    pub(crate) fn insert(&mut self, unit: RegisterUnitId) {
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

    pub(crate) fn contains(&self, unit: RegisterUnitId) -> bool {
        let index = usize::from(unit.0);
        if index < RegisterMask::CAPACITY {
            self.inline.contains(index)
        } else {
            self.overflow
                .get((index - RegisterMask::CAPACITY) / 64)
                .is_some_and(|word| word & (1u64 << (index % 64)) != 0)
        }
    }

    pub(crate) fn extend_slice(&mut self, units: &[RegisterUnitId]) {
        for &unit in units {
            self.insert(unit);
        }
    }

    pub(crate) fn union_with(&mut self, other: &Self) {
        self.inline |= other.inline;
        if other.overflow.len() > self.overflow.len() {
            self.overflow.resize(other.overflow.len(), 0);
        }
        for (word, &additional) in self.overflow.iter_mut().zip(&other.overflow) {
            *word |= additional;
        }
    }

    pub(crate) fn subtract(&mut self, other: &Self) {
        self.inline &= !other.inline;
        for (word, &excluded) in self.overflow.iter_mut().zip(&other.overflow) {
            *word &= !excluded;
        }
    }

    pub(crate) fn is_disjoint(&self, other: &Self) -> bool {
        !self.inline.intersects(other.inline)
            && self
                .overflow
                .iter()
                .zip(&other.overflow)
                .all(|(left, right)| left & right == 0)
    }

    pub(crate) fn to_sorted_vec(&self) -> Vec<RegisterUnitId> {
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
