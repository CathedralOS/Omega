// Maintains `EncodedIntegerTypes`, the sorted, deduplicated catalog of
// fixed-width `ClosedIntegerType` descriptors seen while encoding a module.
use crate::CodecError;
use semantic_vocabulary::{ClosedIntegerType, IntegerType};

/// Integer descriptors recorded while encoding a declaration or a complete program.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EncodedIntegerTypes(Vec<(IntegerType, ClosedIntegerType)>); // Strictly sorted and unique by `IntegerType`.

impl EncodedIntegerTypes {
    // Check the first and last entries before binary searching the interior so
    // boundary hits and out-of-range inserts skip binary search.
    fn search_integer(&self, integer: IntegerType) -> Result<usize, usize> {
        let Some((&(first_key, _), rest)) = self.0.split_first() else {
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
            std::cmp::Ordering::Greater => return Err(self.0.len()),
            std::cmp::Ordering::Equal => return Ok(self.0.len() - 1),
            std::cmp::Ordering::Less => {}
        }
        match middle.binary_search_by_key(&integer, |&(key, _)| key) {
            Ok(offset) => Ok(1 + offset),
            Err(offset) => Err(1 + offset),
        }
    }

    pub(crate) fn record(&mut self, integer: IntegerType) -> Result<(), CodecError> {
        // The fixed-width catalog supplies storage descriptors. Unbounded
        // computational types carry their complete identity in the sign.
        if integer.width().is_none() {
            return Ok(());
        }
        // Fast path for monotonically increasing inserts: append in O(1)
        // without searching or shifting elements.
        if let Some(&(last_key, _)) = self.0.last() {
            match last_key.cmp(&integer) {
                std::cmp::Ordering::Less => {
                    let closed = ClosedIntegerType::try_from(integer)
                        .map_err(CodecError::IntegerWidthClosure)?;
                    self.0.push((integer, closed));
                    return Ok(());
                }
                std::cmp::Ordering::Equal => return Ok(()),
                std::cmp::Ordering::Greater => {}
            }
        } else {
            let closed =
                ClosedIntegerType::try_from(integer).map_err(CodecError::IntegerWidthClosure)?;
            self.0.push((integer, closed));
            return Ok(());
        }
        if let Err(insert_index) = self.search_integer(integer) {
            let closed =
                ClosedIntegerType::try_from(integer).map_err(CodecError::IntegerWidthClosure)?;
            self.0.insert(insert_index, (integer, closed));
        }
        Ok(())
    }

    pub fn merge(&mut self, other: Self) {
        if other.0.is_empty() {
            return;
        }
        if self.0.is_empty() {
            self.0 = other.0;
            return;
        }
        if self
            .0
            .last()
            .is_some_and(|&(last_key, _)| last_key < other.0[0].0)
        {
            self.0.extend(other.0);
            return;
        }
        if other.0.len() == 1 {
            let (integer, closed) = other.0[0];
            match self.search_integer(integer) {
                Ok(slot) => self.0[slot].1 = closed,
                Err(slot) => self.0.insert(slot, (integer, closed)),
            }
            return;
        }
        let left = std::mem::take(&mut self.0);
        let right = other.0;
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
        self.0 = merged;
    }

    /// A raw input must name a descriptor this module actually retains.
    /// Independently constructed native constants use the core closed types.
    pub fn integer(&self, integer: IntegerType) -> Result<ClosedIntegerType, CodecError> {
        if integer.width().is_none() {
            return Err(CodecError::IntegerWidthClosure(
                semantic_vocabulary::IntegerWidthClosureError::Unbounded(integer.sign()),
            ));
        }
        self.search_integer(integer)
            .map(|slot| self.0[slot].1)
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
        assert_eq!(left.0.len(), 1);
        assert!(left.integer(unbounded).is_err());
        assert!(left.integer(i32_t).is_err());

        // Empty-into-nonempty and nonempty-into-empty fast paths.
        left.merge(EncodedIntegerTypes::default());
        assert_eq!(left.0.len(), 1);
        let mut into_empty = EncodedIntegerTypes::default();
        into_empty.merge(left.clone());
        assert_eq!(into_empty, left);

        // Overlapping two-pointer merge.
        right.record(i32_t).unwrap();
        right.record(u8_t).unwrap();
        right.record(u64_t).unwrap();
        left.merge(right);
        assert_eq!(left.0.len(), 3);

        // Disjoint tail-append fast path.
        let mut tail = EncodedIntegerTypes::default();
        tail.record(i128_t).unwrap();
        left.merge(tail);
        assert_eq!(left.0.len(), 4);
        assert!(left.0.windows(2).all(|pair| pair[0].0 < pair[1].0));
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
