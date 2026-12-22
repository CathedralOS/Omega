// Immutable plain-element sequence backing `ElementViewBacking::ProviderElements`
// for `CoreResident` borrowed element slices.

use crate::boundary::values::TerminalStructuralValue;
use crate::storage::element_views::immutable_sequence::ImmutableStructuralSequence;
use std::ops::Range;
use std::sync::Arc;

#[derive(Clone, Default)]
pub(crate) struct PlainElementSequence {
    sequence: Option<Arc<ImmutableStructuralSequence>>,
}

impl PlainElementSequence {
    pub(crate) fn from_sequence(sequence: Arc<ImmutableStructuralSequence>) -> Self {
        if sequence.len() == 0 {
            Self::default()
        } else {
            Self {
                sequence: Some(sequence),
            }
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.sequence.as_ref().map_or(0, |sequence| sequence.len())
    }

    pub(crate) fn element(&self, position: usize) -> Option<&TerminalStructuralValue> {
        self.sequence.as_deref()?.element(position)
    }

    pub(crate) fn iter_range(&self, range: Range<usize>) -> PlainElementIter<'_> {
        let slice = match &self.sequence {
            Some(sequence) => {
                let clamped_start = range.start.min(sequence.len());
                let clamped_end = range.end.min(sequence.len()).max(clamped_start);
                &sequence.as_slice()[clamped_start..clamped_end]
            }
            None => &[],
        };
        PlainElementIter { iter: slice.iter() }
    }
}

pub(crate) struct PlainElementIter<'a> {
    iter: std::slice::Iter<'a, TerminalStructuralValue>,
}

impl<'a> Iterator for PlainElementIter<'a> {
    type Item = &'a TerminalStructuralValue;

    fn next(&mut self) -> Option<Self::Item> {
        self.iter.next()
    }
}

#[cfg(test)]
mod tests {
    use super::PlainElementSequence;
    use crate::boundary::values::TerminalStructuralValue;
    use crate::storage::element_views::immutable_sequence::ImmutableStructuralSequence;
    use semantic_vocabulary::StructuralTypeId;
    use std::sync::Arc;

    fn dummy_structural_value(ordinal: u64) -> TerminalStructuralValue {
        TerminalStructuralValue {
            opaque_identity: ordinal,
            path: Vec::new(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        }
    }

    #[test]
    fn plain_element_sequence_indexes_and_iterates_windowed_ranges() {
        let count = 16usize;
        let backing = Arc::new(
            ImmutableStructuralSequence::from_values(
                count,
                (0..count).map(|ordinal| Ok(dummy_structural_value(ordinal as u64))),
                None,
            )
            .unwrap(),
        );
        let sequence = PlainElementSequence::from_sequence(backing);
        assert_eq!(sequence.len(), count);
        assert_eq!(sequence.element(7).unwrap().opaque_identity, 7);
        assert!(sequence.element(count).is_none());
        let observed: Vec<_> = sequence
            .iter_range(3..7)
            .map(|value| value.opaque_identity)
            .collect();
        assert_eq!(observed, vec![3, 4, 5, 6]);
        assert_eq!(PlainElementSequence::default().len(), 0);
        assert_eq!(PlainElementSequence::default().iter_range(0..4).count(), 0);
    }
}
