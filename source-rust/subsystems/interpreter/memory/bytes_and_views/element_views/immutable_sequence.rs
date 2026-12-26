// Fixed-length, lease-accounted storage for element views and their page tables.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};

pub(crate) type ImmutableStructuralSequence = ImmutableSequence<TerminalStructuralValue>;

pub(crate) struct ImmutableSequence<T> {
    pub(super) elements: Vec<T>,
    _lease: Option<EvaluationStorageLease>, // Held solely so dropping the sequence refunds its reserved payload bytes to the sponsor.
}

impl<T> ImmutableSequence<T> {
    pub(crate) fn collect(
        length: usize,
        values: impl IntoIterator<Item = Result<T, TerminalInterpretError>>,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<Self, TerminalInterpretError> {
        // Reserve sponsor payload budget before allocating so over-budget sequences fail without
        // touching the allocator; on allocation failure `lease` drops and refunds automatically.
        let bytes = length
            .checked_mul(std::mem::size_of::<T>())
            .ok_or(malformed())?;
        let payload_bytes = u64::try_from(bytes).map_err(|_| malformed())?;
        let lease = account
            .map(|account| account.reserve_storage(0, payload_bytes))
            .transpose()
            .map_err(TerminalInterpretError::Storage)?;
        let mut elements = Vec::new();
        elements.try_reserve_exact(length).map_err(|reason| {
            TerminalInterpretError::StorageAllocationFailed {
                requested_bytes: bytes,
                reason: reason.to_string().into(),
            }
        })?;
        let mut values = values.into_iter();
        for _ in 0..length {
            let value = values.next().ok_or(malformed())??;
            elements.push(value);
        }
        if values.next().is_some() {
            return Err(malformed());
        }
        Ok(Self {
            elements,
            _lease: lease,
        })
    }

    pub(crate) fn len(&self) -> usize {
        self.elements.len()
    }

    pub(crate) fn element(&self, position: usize) -> Option<&T> {
        self.elements.get(position)
    }

    pub(crate) fn as_slice(&self) -> &[T] {
        &self.elements
    }
}

impl ImmutableStructuralSequence {
    pub(crate) fn from_values(
        length: usize,
        values: impl IntoIterator<Item = Result<TerminalStructuralValue, TerminalInterpretError>>,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<Self, TerminalInterpretError> {
        let checked = values.into_iter().map(|row| {
            let value = row?;
            // Stored sequence elements must be whole, unqualified structural values.
            if !value.path.is_empty()
                || !value.qualifications.is_empty()
                || !value.projected_qualifications.is_empty()
            {
                return Err(malformed());
            }
            Ok(value)
        });
        Self::collect(length, checked, account)
    }
}
