// Maintains `EncodedIntegerTypes`, the sorted, deduplicated catalog of
// fixed-width `ClosedIntegerType` descriptors seen while encoding a module.
use crate::CodecError;
use semantic_vocabulary::{
    ClosedIntegerType, IntegerCarrier, IntegerSign, IntegerType, IntegerWidth,
};

/// Integer descriptors recorded while encoding a declaration or a complete program.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EncodedIntegerTypes {
    entries: Vec<(IntegerType, ClosedIntegerType)>, // Strictly sorted and unique by `IntegerType`.
    // Exact membership bitsets mirroring fixed signed/unsigned widths 1..=128 in `entries`.
    fixed_signed_bits: u128,
    fixed_unsigned_bits: u128,
}

#[inline(always)]
fn fixed_width_bit(integer: IntegerType) -> Option<(IntegerSign, u128)> {
    match (integer.carrier(), integer.sign(), integer.width()) {
        (IntegerCarrier::Fixed, sign, Some(IntegerWidth::Bits(bits)))
            if (1..=128).contains(&bits) =>
        {
            Some((sign, 1u128 << (bits - 1)))
        }
        (IntegerCarrier::Fixed, _, Some(IntegerWidth::Bits(_) | IntegerWidth::Parameter(_)))
        | (IntegerCarrier::Fixed, _, None)
        | (IntegerCarrier::Unbounded | IntegerCarrier::Address, _, _) => None,
    }
}

impl EncodedIntegerTypes {
    #[inline(always)]
    fn contains_fixed_bit(&self, integer: IntegerType) -> bool {
        match fixed_width_bit(integer) {
            Some((IntegerSign::Signed, bit)) => self.fixed_signed_bits & bit != 0,
            Some((IntegerSign::Unsigned, bit)) => self.fixed_unsigned_bits & bit != 0,
            None => false,
        }
    }

    #[inline(always)]
    fn mark_fixed_bit(&mut self, integer: IntegerType) {
        if let Some((sign, bit)) = fixed_width_bit(integer) {
            match sign {
                IntegerSign::Signed => self.fixed_signed_bits |= bit,
                IntegerSign::Unsigned => self.fixed_unsigned_bits |= bit,
            }
        }
    }

    // Check the first and last entries before binary searching the interior so
    // boundary hits and out-of-range inserts skip binary search.
    fn search_integer(&self, integer: IntegerType) -> Result<usize, usize> {
        let Some((&(first_key, _), rest)) = self.entries.split_first() else {
            return Err(0);
        };
        match integer.cmp(&first_key) {
            std::cmp::Ordering::Less => return Err(0),
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Greater => {}
        }
        let Some((&(last_key, _), middle)) = rest.split_last() else {
            return Err(1);
        };
        match integer.cmp(&last_key) {
            std::cmp::Ordering::Greater => return Err(self.entries.len()),
            std::cmp::Ordering::Equal => return Ok(self.entries.len() - 1),
            std::cmp::Ordering::Less => {}
        }
        match middle.binary_search_by_key(&integer, |&(key, _)| key) {
            Ok(offset) => Ok(1 + offset),
            Err(offset) => Err(1 + offset),
        }
    }

    #[inline(always)]
    pub(crate) fn record(&mut self, integer: IntegerType) -> Result<(), CodecError> {
        // The fixed-width catalog supplies storage descriptors. Unbounded
        // computational types carry their complete identity in the sign.
        if integer.width().is_none() || self.contains_fixed_bit(integer) {
            return Ok(());
        }
        self.record_slow(integer)
    }

    #[cold]
    #[inline(never)]
    fn record_slow(&mut self, integer: IntegerType) -> Result<(), CodecError> {
        // Fast path for monotonically increasing inserts: append in O(1)
        // without searching or shifting elements.
        if let Some(&(last_key, _)) = self.entries.last() {
            match last_key.cmp(&integer) {
                std::cmp::Ordering::Less => {
                    let closed = ClosedIntegerType::try_from(integer)
                        .map_err(CodecError::IntegerWidthClosure)?;
                    self.entries.push((integer, closed));
                    self.mark_fixed_bit(integer);
                    return Ok(());
                }
                std::cmp::Ordering::Equal => {
                    self.mark_fixed_bit(integer);
                    return Ok(());
                }
                std::cmp::Ordering::Greater => {}
            }
        } else {
            let closed =
                ClosedIntegerType::try_from(integer).map_err(CodecError::IntegerWidthClosure)?;
            self.entries.push((integer, closed));
            self.mark_fixed_bit(integer);
            return Ok(());
        }
        if let Err(insert_index) = self.search_integer(integer) {
            let closed =
                ClosedIntegerType::try_from(integer).map_err(CodecError::IntegerWidthClosure)?;
            self.entries.insert(insert_index, (integer, closed));
            self.mark_fixed_bit(integer);
        }
        Ok(())
    }

    pub fn merge(&mut self, other: Self) {
        if other.entries.is_empty() {
            return;
        }
        if self.entries.is_empty() {
            *self = other;
            return;
        }
        self.fixed_signed_bits |= other.fixed_signed_bits;
        self.fixed_unsigned_bits |= other.fixed_unsigned_bits;
        if self
            .entries
            .last()
            .is_some_and(|&(last_key, _)| last_key < other.entries[0].0)
        {
            self.entries.extend(other.entries);
            return;
        }
        if other.entries.len() == 1 {
            let (integer, closed) = other.entries[0];
            match self.search_integer(integer) {
                Ok(slot) => self.entries[slot].1 = closed,
                Err(slot) => self.entries.insert(slot, (integer, closed)),
            }
            return;
        }
        let left = std::mem::take(&mut self.entries);
        let right = other.entries;
        let mut merged = Vec::with_capacity(left.len() + right.len());
        let mut left_index = 0usize;
        let mut right_index = 0usize;
        while left_index < left.len() && right_index < right.len() {
            match left[left_index].0.cmp(&right[right_index].0) {
                std::cmp::Ordering::Less => {
                    merged.push(left[left_index]);
                    left_index += 1;
                }
                std::cmp::Ordering::Greater => {
                    merged.push(right[right_index]);
                    right_index += 1;
                }
                std::cmp::Ordering::Equal => {
                    merged.push(right[right_index]);
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        if left_index < left.len() {
            merged.extend_from_slice(&left[left_index..]);
        }
        if right_index < right.len() {
            merged.extend_from_slice(&right[right_index..]);
        }
        self.entries = merged;
    }

    /// A raw input must name a descriptor this module actually retains.
    /// Independently constructed native constants use the core closed types.
    pub fn integer(&self, integer: IntegerType) -> Result<ClosedIntegerType, CodecError> {
        if integer.width().is_none() {
            return Err(CodecError::IntegerWidthClosure(
                semantic_vocabulary::IntegerWidthClosureError::Unbounded(integer.sign()),
            ));
        }
        if self.contains_fixed_bit(integer) {
            return ClosedIntegerType::try_from(integer).map_err(CodecError::IntegerWidthClosure);
        }
        self.search_integer(integer)
            .map(|slot| self.entries[slot].1)
            .map_err(|_| {
                CodecError::MalformedStructuralFoundation(
                    "integer type is not retained by this closed module",
                )
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::IntegerSign;

    #[test]
    fn record_merge_and_lookup_keep_sorted_unique_closed_integer_types() {
        let mut left = EncodedIntegerTypes::default();
        let mut right = EncodedIntegerTypes::default();
        let u64_t = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let i32_t = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let u8_t = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i128_t = IntegerType::new(IntegerSign::Signed, 128).unwrap();
        let unbounded = IntegerType::unbounded(IntegerSign::Signed);

        left.record(u64_t).unwrap();
        left.record(u64_t).unwrap();
        left.record(unbounded).unwrap();
        assert_eq!(left.entries.len(), 1);
        assert!(left.integer(unbounded).is_err());
        assert!(left.integer(i32_t).is_err());

        // Empty-into-nonempty and nonempty-into-empty fast paths.
        left.merge(EncodedIntegerTypes::default());
        assert_eq!(left.entries.len(), 1);
        let mut into_empty = EncodedIntegerTypes::default();
        into_empty.merge(left.clone());
        assert_eq!(into_empty, left);

        // Overlapping two-pointer merge.
        right.record(i32_t).unwrap();
        right.record(u8_t).unwrap();
        right.record(u64_t).unwrap();
        left.merge(right);
        assert_eq!(left.entries.len(), 3);

        // Disjoint tail-append fast path.
        let mut tail = EncodedIntegerTypes::default();
        tail.record(i128_t).unwrap();
        left.merge(tail);
        assert_eq!(left.entries.len(), 4);
        assert!(left.entries.windows(2).all(|pair| pair[0].0 < pair[1].0));
        assert_eq!(
            left.integer(u64_t).unwrap(),
            ClosedIntegerType::try_from(u64_t).unwrap()
        );
        assert_eq!(
            left.integer(i32_t).unwrap(),
            ClosedIntegerType::try_from(i32_t).unwrap()
        );
        assert_eq!(
            left.integer(u8_t).unwrap(),
            ClosedIntegerType::try_from(u8_t).unwrap()
        );
        assert_eq!(
            left.integer(i128_t).unwrap(),
            ClosedIntegerType::try_from(i128_t).unwrap()
        );
    }
}
