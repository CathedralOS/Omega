use crate::CodecError;
use semantic_vocabulary::{ClosedIntegerType, IntegerType};
use std::collections::BTreeMap;

/// Integer descriptors recorded while encoding a declaration or a complete program.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EncodedIntegerTypes(BTreeMap<IntegerType, ClosedIntegerType>);

impl EncodedIntegerTypes {
    pub(crate) fn record(&mut self, integer: IntegerType) -> Result<(), CodecError> {
        // The fixed-width catalog supplies storage descriptors. Unbounded
        // computational types carry their complete identity in the sign.
        if integer.width().is_none() {
            return Ok(());
        }
        if let std::collections::btree_map::Entry::Vacant(vacant) = self.0.entry(integer) {
            let closed =
                ClosedIntegerType::try_from(integer).map_err(CodecError::IntegerWidthClosure)?;
            vacant.insert(closed);
        }
        Ok(())
    }

    pub fn merge(&mut self, other: Self) {
        self.0.extend(other.0);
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
            .get(&integer)
            .copied()
            .ok_or(CodecError::MalformedStructuralFoundation(
                "integer type is not retained by this closed module",
            ))
    }
}
