// A borrow and all its windows share stable references to the resident cells
// they have projected. The address table owns the actual mutable contents.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use crate::storage::element_views::immutable_sequence::ImmutableSequence;
use build_model::accounting::EvaluationInvocationAccount;
use semantic_vocabulary::StructuralTypeId;
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

const PAGE: usize = 64;

type Page = ImmutableSequence<OnceLock<TerminalStructuralValue>>;

struct Sequence {
    base: u64,
    stride: u64,
    element: StructuralTypeId,
    length: usize,
    pages: ImmutableSequence<OnceLock<Page>>,
    // Shared by every window. The collector only needs to visit the span
    // that could contain published elements, even for a very large slice.
    first: AtomicUsize,
    end: AtomicUsize,
}

fn slots<T>(
    length: usize,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<ImmutableSequence<OnceLock<T>>, TerminalInterpretError> {
    ImmutableSequence::collect(length, (0..length).map(|_| Ok(OnceLock::new())), account)
}

#[derive(Clone)]
pub(crate) struct PlainElementSequence(Arc<Sequence>);

impl PlainElementSequence {
    pub(crate) fn new(
        base: u64,
        stride: u64,
        element: StructuralTypeId,
        length: usize,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<Self, TerminalInterpretError> {
        let pages = slots(length.div_ceil(PAGE), account)?;
        Ok(Self(Arc::new(Sequence {
            base,
            stride,
            element,
            length,
            pages,
            first: AtomicUsize::new(length),
            end: AtomicUsize::new(0),
        })))
    }

    pub(crate) fn len(&self) -> usize {
        self.0.length
    }
    pub(crate) fn stride(&self) -> u64 {
        self.0.stride
    }

    pub(crate) fn element(&self, position: usize) -> Option<&TerminalStructuralValue> {
        self.0
            .pages
            .element(position / PAGE)?
            .get()?
            .element(position % PAGE)?
            .get()
    }

    pub(crate) fn prepare(
        &self,
        position: usize,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<(u64, StructuralTypeId, &OnceLock<TerminalStructuralValue>), TerminalInterpretError>
    {
        if position >= self.len() {
            return Err(malformed());
        }
        let address = self
            .0
            .base
            .checked_add(
                self.0
                    .stride
                    .checked_mul(position as u64)
                    .ok_or(malformed())?,
            )
            .ok_or(malformed())?;
        let page = &self.0.pages.as_slice()[position / PAGE];
        if page.get().is_none() {
            let length = PAGE.min(self.len() - position / PAGE * PAGE);
            page.set(slots(length, account)?).map_err(|_| malformed())?;
        }
        let slot = &page.get().ok_or(malformed())?.as_slice()[position % PAGE];
        if slot.get().is_none() {
            // Widen before publishing. A failed decode can leave an empty
            // slot in the span, which the iterator already skips.
            self.0.first.fetch_min(position, Ordering::Relaxed);
            self.0.end.fetch_max(position + 1, Ordering::Relaxed);
        }
        Ok((address, self.0.element, slot))
    }

    pub(crate) fn iter_range(&self, range: Range<usize>) -> PlainElementIter<'_> {
        PlainElementIter {
            sequence: self,
            positions: range.start.max(self.0.first.load(Ordering::Relaxed))
                ..range.end.min(self.0.end.load(Ordering::Relaxed)),
        }
    }
}

pub(crate) struct PlainElementIter<'a> {
    sequence: &'a PlainElementSequence,
    positions: Range<usize>,
}

impl<'a> Iterator for PlainElementIter<'a> {
    type Item = (usize, &'a TerminalStructuralValue);

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(position) = self.positions.next() {
            if let Some(page) = self.sequence.0.pages.as_slice()[position / PAGE].get() {
                if let Some(value) = page.as_slice()[position % PAGE].get() {
                    return Some((position, value));
                }
            } else {
                self.positions.start = (position / PAGE + 1) * PAGE;
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows_share_only_touched_pages_and_preserve_sparse_positions() {
        let ty = StructuralTypeId::new(1).unwrap();
        let sequence = PlainElementSequence::new(1024, 8, ty, 49_152, None).unwrap();
        let window = sequence.clone();
        assert!(window.iter_range(0..usize::MAX).next().is_none());
        for position in [74, 5, 49_151] {
            let (address, element, slot) = sequence.prepare(position, None).unwrap();
            assert_eq!((address, element), (1024 + 8 * position as u64, ty));
            slot.set(TerminalStructuralValue::minted(address, ty, Vec::new()))
                .unwrap();
            assert_eq!(window.element(position).unwrap().opaque_identity, address);
            if position == 74 {
                assert_eq!(window.iter_range(0..usize::MAX).positions, 74..75);
            }
        }
        assert_eq!(
            sequence
                .0
                .pages
                .as_slice()
                .iter()
                .filter(|page| page.get().is_some())
                .count(),
            3
        );
        assert!(sequence.prepare(sequence.len(), None).is_err());
        assert_eq!(
            window
                .iter_range(0..usize::MAX)
                .map(|(i, _)| i)
                .collect::<Vec<_>>(),
            [5, 74, 49_151]
        );
        assert_eq!(
            window
                .iter_range(6..49_151)
                .map(|(position, _)| position)
                .collect::<Vec<_>>(),
            [74]
        );
    }
}
