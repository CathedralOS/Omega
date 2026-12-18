// Fixed-width integer type narrowed to an inclusive `[minimum, maximum]` range.
//
// `BoundedIntegerType::new` enforces three invariants at construction so
// downstream checks can trust every instance: `integer_type` must be a
// `IntegerCarrier::Fixed` carrier (never `Address` or `Unbounded`), both
// endpoints must be admitted by `integer_type`, and `minimum <= maximum` so
// the interval is always non-empty.

// Provenance: boundary and invalid-carrier tests live in `tests.rs`.

use crate::{IntegerCarrier, IntegerType, IntegerValue, PropositionError};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct BoundedIntegerType {
    integer_type: IntegerType, // Always `IntegerCarrier::Fixed`.
    minimum: IntegerValue,     // Admitted by `integer_type`; `<= maximum`.
    maximum: IntegerValue,     // Admitted by `integer_type`; `>= minimum`.
}

impl BoundedIntegerType {
    pub fn new(
        integer_type: IntegerType,
        minimum: IntegerValue,
        maximum: IntegerValue,
    ) -> Result<Self, PropositionError> {
        if integer_type.carrier() != IntegerCarrier::Fixed
            || !integer_type.admits(minimum)
            || !integer_type.admits(maximum)
            || minimum > maximum
        {
            return Err(PropositionError::InvalidIntegerRange {
                integer_type,
                minimum,
                maximum,
            });
        }
        Ok(Self {
            integer_type,
            minimum,
            maximum,
        })
    }

    pub const fn integer_type(self) -> IntegerType {
        self.integer_type
    }
    pub const fn minimum(self) -> IntegerValue {
        self.minimum
    }
    pub const fn maximum(self) -> IntegerValue {
        self.maximum
    }

    pub fn contains(self, value: IntegerValue) -> bool {
        self.integer_type.admits(value) && self.minimum <= value && value <= self.maximum
    }
}

#[cfg(test)]
mod tests;
