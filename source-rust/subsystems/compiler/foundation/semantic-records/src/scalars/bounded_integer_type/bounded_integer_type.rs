use crate::{IntegerCarrier, IntegerType, IntegerValue, PropositionError};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct BoundedIntegerType {
    integer_type: IntegerType,
    minimum: IntegerValue,
    maximum: IntegerValue,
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
