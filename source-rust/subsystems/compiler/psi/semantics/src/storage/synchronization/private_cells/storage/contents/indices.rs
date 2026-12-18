// Resolves bounded runtime array reads and writes (`Segment::FixedRange`)
// against sparsely stored aggregate elements and range defaults.

use super::{Aggregate, BranchConditions, Scalar, ScalarFact, Segment, Stored};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

// In the sparse field table a range starting at an index holds the default for
// unwritten elements until the next range starts. Exact elements take priority.
fn from_index(start: u64) -> Segment {
    Segment::FixedRange {
        start,
        end: u64::MAX,
    }
}

impl Aggregate {
    pub(super) fn default_for(&self, key: &Segment) -> &Stored {
        let index = match key {
            Segment::FixedIndex(index) | Segment::FixedRange { start: index, .. } => *index,
            _ => return self.fill.contents(),
        };
        self.fields
            .iter()
            .filter_map(|(key, value)| match key {
                Segment::FixedRange { start, .. } if *start <= index => Some((*start, value)),
                _ => None,
            })
            .max_by_key(|(start, _)| *start)
            .map_or_else(|| self.fill.contents(), |(_, value)| value)
    }
}

impl Stored {
    /// Visit each explicit resident and each default that supplies at least one
    /// unwritten element in the window. Cost depends on stored facts, not extent.
    fn index_keys(&self, start: u64, end: u64) -> Vec<Segment> {
        let Self::Aggregate(array) = self else {
            return if start < end {
                vec![from_index(start)]
            } else {
                Vec::new()
            };
        };
        let mut elements = Vec::new();
        let mut boundaries = vec![start, end];
        for (key, _) in &array.fields {
            match *key {
                Segment::FixedIndex(i) if (start..end).contains(&i) => elements.push(i),
                Segment::FixedRange { start: i, .. } if start < i && i < end => boundaries.push(i),
                _ => {}
            }
        }
        if elements.len() > 1 && !elements.is_sorted() {
            elements.sort_unstable();
        }
        if boundaries.len() > 1 && !boundaries.is_sorted() {
            boundaries.sort_unstable();
        }
        let mut keys = Vec::with_capacity(elements.len() + boundaries.len() - 1);
        keys.extend(elements.iter().copied().map(Segment::FixedIndex));
        let mut remaining = elements.as_slice();
        for window in boundaries.windows(2) {
            // Emit the range default for this sub-window only if fewer explicit
            // indices lie in it than its width, leaving at least one unwritten slot.
            let count = remaining.partition_point(|i| *i < window[1]);
            if (count as u128) < u128::from(window[1] - window[0]) {
                keys.push(from_index(window[0]));
            }
            remaining = &remaining[count..];
        }
        keys
    }

    fn literal_byte(byte: u8) -> Self {
        Self::Scalar(ScalarFact::Literal(Scalar::Integer {
            scalar_type: IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid"),
            value: IntegerValue::Unsigned(byte.into()),
        }))
    }

    pub(in super::super) fn read(&self, path: &[Segment]) -> Self {
        if let Self::LiteralBytes(bytes) = self {
            return match path {
                [] => self.clone(),
                [Segment::FixedIndex(index)] => usize::try_from(*index)
                    .ok()
                    .and_then(|i| bytes.get(i))
                    .copied()
                    .map_or(Self::Unknown, Self::literal_byte),
                [Segment::FixedRange { start, end }] => {
                    let window = usize::try_from(*start)
                        .ok()
                        .zip(usize::try_from(*end).ok())
                        .and_then(|(start, end)| bytes.get(start..end));
                    let Some(window) = window else {
                        return Self::Unknown;
                    };
                    if window.is_empty() {
                        return Self::Unknown;
                    }
                    // Each possible octet contributes once, regardless of the literal's length.
                    let mut present = [false; 256];
                    for byte in window {
                        present[usize::from(*byte)] = true;
                    }
                    (u8::MIN..=u8::MAX)
                        .filter(|&byte| present[usize::from(byte)])
                        .map(Self::literal_byte)
                        .reduce(|mut a, b| {
                            a.join(&b);
                            a
                        })
                        .unwrap_or_default()
                }
                _ => Self::Unknown,
            };
        }
        let Some(position) = path
            .iter()
            .position(|part| matches!(part, Segment::FixedRange { .. }))
        else {
            return self.project(path).clone();
        };
        let array = self.project(&path[..position]);
        let Segment::FixedRange { start, end } = path[position] else {
            unreachable!()
        };
        let tail = &path[position + 1..];
        let mut values = array
            .index_keys(start, end)
            .into_iter()
            .map(|key| array.field(&key).read(tail));
        let mut result = values.next().unwrap_or_default();
        for other in values {
            result.join(&other);
        }
        result
    }

    pub(in super::super) fn write(
        &mut self,
        path: &[Segment],
        new: &Self,
        alternatives: Option<(BranchConditions, BranchConditions)>,
    ) {
        let Some(position) = path
            .iter()
            .position(|part| matches!(part, Segment::FixedRange { .. }))
        else {
            let old = self.project_mut(path);
            if let Some(paths) = alternatives {
                old.join_on(new, paths);
            } else {
                *old = new.clone();
            }
            return;
        };
        let array = self.project_mut(&path[..position]);
        let Segment::FixedRange { start, end } = path[position] else {
            unreachable!()
        };
        // Save the old default to the right before introducing a new one on
        // the left. A write through a subslice cannot affect its neighbors.
        if end < u64::MAX {
            array.field_mut(&from_index(end));
        }
        for key in array.index_keys(start, end) {
            // Even on the selected arm, a range can write a different element.
            let write_path = alternatives.map_or(BranchConditions::ANY, |(_, written)| written);
            array.field_mut(&key).write(
                &path[position + 1..],
                new,
                Some((BranchConditions::ANY, write_path)),
            );
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::synchronization::Scalar;
    use crate::synchronization::progress::ScalarFact;
    use semantic_vocabulary::ScalarType;

    #[test]
    fn a_sparse_array_preserves_its_unwritten_elements_after_an_unknown_selection() {
        let mut array = Stored::ZERO;
        let held = Stored::Scalar(ScalarFact::Literal(Scalar::Boolean(true)));
        let element = Segment::FixedIndex(19);
        array.write(std::slice::from_ref(&element), &held, None);
        let all = Segment::FixedRange {
            start: 0,
            end: u64::MAX,
        };
        let values = |stored: Stored| {
            let mut bits = Vec::new();
            stored
                .visit_scalars(ScalarType::Boolean, |v| bits.push(v.literal().unwrap()))
                .unwrap();
            (
                bits.contains(&Scalar::Boolean(false)),
                bits.contains(&Scalar::Boolean(true)),
            )
        };
        assert_eq!(values(array.read(std::slice::from_ref(&all))), (true, true));
        array.write(&[all], &held, None);
        assert_eq!(values(array.read(&[element])), (false, true));
        assert_eq!(values(array.read(&[Segment::FixedIndex(20)])), (true, true));
    }
    #[test]
    fn joining_overlapping_writes_preserves_cells_outside_both_windows() {
        let mut left = Stored::ZERO;
        let mut right = Stored::ZERO;
        let held = Stored::Scalar(ScalarFact::Literal(Scalar::Boolean(true)));
        left.write(&[Segment::FixedRange { start: 2, end: 5 }], &held, None);
        right.write(&[Segment::FixedRange { start: 4, end: 7 }], &held, None);
        left.join(&right);
        let values = |i| {
            let mut can_be_held = false;
            let mut can_be_free = false;
            left.read(&[Segment::FixedIndex(i)])
                .visit_scalars(ScalarType::Boolean, |v| match v.literal().unwrap() {
                    Scalar::Boolean(true) => can_be_held = true,
                    Scalar::Boolean(false) => can_be_free = true,
                    _ => unreachable!(),
                })
                .unwrap();
            (can_be_free, can_be_held)
        };
        for i in 0..9 {
            assert_eq!(values(i), (true, (2..7).contains(&i)), "element {i}");
        }
    }
}
