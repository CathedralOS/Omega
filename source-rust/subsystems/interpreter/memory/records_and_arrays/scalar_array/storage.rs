// Storage-metered flat element buffer (`ScalarArrayStorage`) shared by portable
// scalar-array snapshots and copy-on-write runtime `ScalarCell` arrays.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::storage::scalar_storage::ScalarCell;
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};

#[derive(record_storage::Record)]
pub(crate) struct ScalarArrayStorage<Element> {
    elements: Vec<Element>, // Exact length reserved upfront after `_lease` succeeds.
    #[record(skip)]
    _lease: Option<EvaluationStorageLease>, // Holds `elements.len()` live-storage cells until this buffer drops.
    #[record(skip)]
    account: Option<EvaluationInvocationAccount>, // Retained so `copy` / `observe` meter against the same invocation.
}

impl<Element> ScalarArrayStorage<Element> {
    pub(crate) fn collect(
        count: u64,
        values: impl IntoIterator<Item = Result<Element, TerminalInterpretError>>,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<Self, TerminalInterpretError> {
        // Reserve the storage lease before allocating or pulling from `values`
        // so budget exhaustion fails without evaluating caller iterators.
        let lease = account
            .map(|account| account.reserve_storage(count, 0))
            .transpose()
            .map_err(TerminalInterpretError::Storage)?;
        let length = usize::try_from(count).map_err(|_| malformed())?;
        let requested_bytes = length
            .checked_mul(std::mem::size_of::<Element>())
            .ok_or(malformed())?;
        let mut elements = Vec::new();
        elements.try_reserve_exact(length).map_err(|reason| {
            TerminalInterpretError::StorageAllocationFailed {
                requested_bytes,
                reason: reason.to_string().into(),
            }
        })?;
        let mut values = values.into_iter();
        for _ in 0..length {
            elements.push(values.next().ok_or(malformed())??);
        }
        if values.next().is_some() {
            return Err(malformed());
        }
        Ok(Self {
            elements,
            _lease: lease,
            account: account.cloned(),
        })
    }

    pub(crate) fn copy(&self) -> Result<Self, TerminalInterpretError>
    where
        Element: Clone,
    {
        Self::collect(
            u64::try_from(self.elements.len()).map_err(|_| malformed())?,
            self.elements.iter().cloned().map(Ok),
            self.account.as_ref(),
        )
    }

    pub(crate) fn elements(&self) -> &[Element] {
        &self.elements
    }

    pub(crate) fn elements_mut(&mut self) -> &mut [Element] {
        &mut self.elements
    }
}

impl ScalarArrayStorage<TerminalScalarValue> {
    pub(crate) fn into_cells(
        self,
    ) -> Result<ScalarArrayStorage<ScalarCell>, TerminalInterpretError> {
        let requested_bytes = self
            .elements
            .len()
            .checked_mul(std::mem::size_of::<ScalarCell>())
            .ok_or(malformed())?;
        let mut cells = Vec::new();
        cells
            .try_reserve_exact(self.elements.len())
            .map_err(|reason| TerminalInterpretError::StorageAllocationFailed {
                requested_bytes,
                reason: reason.to_string().into(),
            })?;
        for value in self.elements {
            cells.push(ScalarCell::Local(value));
        }
        Ok(ScalarArrayStorage {
            elements: cells,
            _lease: self._lease,
            account: self.account,
        })
    }
}

impl ScalarArrayStorage<ScalarCell> {
    pub(crate) fn observe(
        &self,
    ) -> Result<ScalarArrayStorage<TerminalScalarValue>, TerminalInterpretError> {
        ScalarArrayStorage::collect(
            u64::try_from(self.elements.len()).map_err(|_| malformed())?,
            self.elements.iter().map(ScalarCell::read),
            self.account.as_ref(),
        )
    }

    pub(crate) fn copy_for_mutation(&self) -> Result<Self, TerminalInterpretError> {
        self.copy()
    }

    pub(crate) fn cells(&self) -> &[ScalarCell] {
        self.elements()
    }
    pub(crate) fn cells_mut(&mut self) -> &mut [ScalarCell] {
        self.elements_mut()
    }
}

impl<Element: PartialEq> PartialEq for ScalarArrayStorage<Element> {
    fn eq(&self, other: &Self) -> bool {
        self.elements == other.elements
    }
}
impl<Element: Eq> Eq for ScalarArrayStorage<Element> {}
impl<Element: std::fmt::Debug> std::fmt::Debug for ScalarArrayStorage<Element> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.elements.fmt(formatter)
    }
}
