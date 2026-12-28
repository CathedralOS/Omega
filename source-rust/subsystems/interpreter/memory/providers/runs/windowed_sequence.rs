// A borrow and all its windows share stable references to the resident cells
// they have projected. The address table owns the actual mutable contents.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use crate::storage::element_views::immutable_sequence::ImmutableSequence;
use build_model::accounting::EvaluationInvocationAccount;
use semantic_vocabulary::StructuralTypeId;
use std::ops::Range;
use std::sync::{Arc, OnceLock};

const PAGE: usize = 64;

// Group sparse pages so a range iterator can skip a whole untouched block
// without scanning every page in a large view.
const BLOCK: usize = PAGE * PAGE;
type Slots<T> = ImmutableSequence<OnceLock<T>>;
type Page = Slots<TerminalStructuralValue>;

struct Sequence {
    base: u64,
    stride: u64,
    element: StructuralTypeId,
    length: usize,
    blocks: Slots<Slots<Page>>,
}

fn slots<T>(
    length: usize,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<Slots<T>, TerminalInterpretError> {
    ImmutableSequence::collect(length, (0..length).map(|_| Ok(OnceLock::new())), account)
}

fn prepare_slots<'a, T>(
    slot: &'a OnceLock<Slots<T>>,
    length: usize,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<&'a Slots<T>, TerminalInterpretError> {
    if slot.get().is_none() {
        slot.set(slots(length, account)?).map_err(|_| malformed())?;
    }
    slot.get().ok_or(malformed())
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
        let blocks = slots(length.div_ceil(BLOCK), account)?;
        Ok(Self(Arc::new(Sequence {
            base,
            stride,
            element,
            length,
            blocks,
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
            .blocks
            .element(position / BLOCK)?
            .get()?
            .element(position % BLOCK / PAGE)?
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
        let block = prepare_slots(
            &self.0.blocks.as_slice()[position / BLOCK],
            (self.len() - position / BLOCK * BLOCK)
                .min(BLOCK)
                .div_ceil(PAGE),
            account,
        )?;
        let page = prepare_slots(
            &block.as_slice()[position % BLOCK / PAGE],
            (self.len() - position / PAGE * PAGE).min(PAGE),
            account,
        )?;
        Ok((address, self.0.element, &page.as_slice()[position % PAGE]))
    }

    pub(crate) fn iter_range(&self, range: Range<usize>) -> PlainElementIter<'_> {
        PlainElementIter {
            sequence: self,
            positions: range.start..range.end.min(self.len()),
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
            let Some(block) = self.sequence.0.blocks.as_slice()[position / BLOCK].get() else {
                self.positions.start = (position / BLOCK + 1).saturating_mul(BLOCK);
                continue;
            };
            if let Some(page) = block.as_slice()[position % BLOCK / PAGE].get() {
                if let Some(value) = page.as_slice()[position % PAGE].get() {
                    return Some((position, value));
                }
            } else {
                self.positions.start = (position / PAGE + 1).saturating_mul(PAGE);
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
        let structural_type_id = StructuralTypeId::new(1).unwrap();
        let sequence =
            PlainElementSequence::new(1024, 8, structural_type_id, 49_159, None).unwrap();
        let window = sequence.clone();
        assert!(window.iter_range(0..usize::MAX).next().is_none());
        for position in [74, 5, 49_158] {
            let (address, element, slot) = sequence.prepare(position, None).unwrap();
            assert_eq!(
                (address, element),
                (1024 + 8 * position as u64, structural_type_id)
            );
            slot.set(TerminalStructuralValue::minted(
                address,
                structural_type_id,
                Vec::new(),
            ))
            .unwrap();
            assert_eq!(window.element(position).unwrap().opaque_identity, address);
        }
        assert_eq!(
            sequence
                .0
                .blocks
                .as_slice()
                .iter()
                .filter_map(OnceLock::get)
                .flat_map(|block| block.as_slice())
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
            [5, 74, 49_158]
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
