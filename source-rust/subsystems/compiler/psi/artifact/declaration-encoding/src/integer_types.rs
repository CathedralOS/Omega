use crate::CodecError;
use semantic_vocabulary::{ClosedIntegerType, IntegerType};

/// Integer descriptors recorded while encoding a declaration or a complete program.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EncodedIntegerTypes(Vec<(IntegerType, ClosedIntegerType)>);

impl EncodedIntegerTypes {
    pub(crate) fn record(&mut self, integer: IntegerType) -> Result<(), CodecError> {
        // The fixed-width catalog supplies storage descriptors. Unbounded
        // computational types carry their complete identity in the sign.
        if integer.width().is_none() {
            return Ok(());
        }
        if let Err(slot) = self.0.binary_search_by_key(&integer, |&(key, _)| key) {
            let closed =
                ClosedIntegerType::try_from(integer).map_err(CodecError::IntegerWidthClosure)?;
            self.0.insert(slot, (integer, closed));
        }
        Ok(())
    }

    pub fn merge(&mut self, other: Self) {
        for (integer, closed) in other.0 {
            match self.0.binary_search_by_key(&integer, |&(key, _)| key) {
                Ok(slot) => self.0[slot].1 = closed,
                Err(slot) => self.0.insert(slot, (integer, closed)),
            }
        }
    }

    /// A raw input must name a descriptor this module actually retains.
    /// Independently constructed native constants use the core closed types.
    pub fn integer(&self, integer: IntegerType) -> Result<ClosedIntegerType, CodecError> {
        if integer.width().is_none() {
            return Err(CodecError::IntegerWidthClosure(
                semantic_vocabulary::IntegerWidthClosureError::Unbounded(integer.sign()),
            ));
        }
        self.0
            .binary_search_by_key(&integer, |&(key, _)| key)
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
        let unbounded = IntegerType::unbounded(IntegerSign::Signed);

        left.record(u64_t).unwrap();
        left.record(u64_t).unwrap();
        left.record(unbounded).unwrap();
        assert_eq!(left.0.len(), 1);
        assert!(left.integer(unbounded).is_err());
        assert!(left.integer(i32_t).is_err());

        right.record(i32_t).unwrap();
        right.record(u8_t).unwrap();
        right.record(u64_t).unwrap();
        left.merge(right);
        assert_eq!(left.0.len(), 3);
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
    }
}
