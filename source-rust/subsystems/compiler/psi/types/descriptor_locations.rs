//! The stored place and path of a descriptor at a specific position in a Psi machine.

use semantic_vocabulary::{BlockId, CanonicalStructuralPathSegment, PlaceId};

pub type DescriptorPosition = (BlockId, u32);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct DescriptorLocation {
    pub root: PlaceId,
    pub path: Vec<DescriptorPathSegment>,
}

pub use crate::ResolvedStructuralPathSegment as DescriptorPathSegment;

/// Returns the portable path when every captured step has a declared counterpart.
pub fn canonical_path(
    path: &[DescriptorPathSegment],
) -> Option<Vec<CanonicalStructuralPathSegment>> {
    path.iter()
        .map(|segment| match segment {
            DescriptorPathSegment::Field(field) => {
                Some(CanonicalStructuralPathSegment::Field(*field))
            }
            DescriptorPathSegment::FixedIndex(index) => {
                Some(CanonicalStructuralPathSegment::FixedIndex(*index))
            }
            DescriptorPathSegment::Case(case) => Some(CanonicalStructuralPathSegment::Case(*case)),
            DescriptorPathSegment::Referent => Some(CanonicalStructuralPathSegment::Referent),
            DescriptorPathSegment::FixedRange { .. }
            | DescriptorPathSegment::RepresentationView { .. }
            | DescriptorPathSegment::RuntimeIndex { .. }
            | DescriptorPathSegment::AnyElement
            | DescriptorPathSegment::UnknownContents
            | DescriptorPathSegment::Extent => None,
        })
        .collect()
}

impl DescriptorLocation {
    /// Retain a captured address without translating its storage steps.
    /// A runtime selector needs its capture point; an extent is metadata.
    pub fn captured(root: PlaceId, path: &[DescriptorPathSegment]) -> Option<Self> {
        if path.iter().any(|step| {
            matches!(
                step,
                DescriptorPathSegment::RuntimeIndex { .. }
                    | DescriptorPathSegment::AnyElement
                    | DescriptorPathSegment::Extent
                    | DescriptorPathSegment::UnknownContents
            )
        }) {
            return None;
        }
        Some(Self {
            root,
            path: path.to_vec(),
        })
    }

    pub fn whole(root: PlaceId) -> Self {
        Self {
            root,
            path: Vec::new(),
        }
    }
    pub fn overlaps(&self, other: &Self) -> bool {
        self.root == other.root && may_overlap(&Default::default(), &self.path, &other.path)
    }
    pub fn contains(&self, other: &Self) -> bool {
        self.root == other.root && other.path.starts_with(&self.path)
    }
    pub fn transported(&self, source: &Self, destination: &Self) -> Option<Self> {
        if !source.contains(self) {
            return None;
        }
        let mut path = destination.path.clone();
        path.extend_from_slice(&self.path[source.path.len()..]);
        Some(Self {
            root: destination.root,
            path,
        })
    }
}

pub fn may_overlap(
    fields: &crate::OverlappingFields,
    left: &[DescriptorPathSegment],
    right: &[DescriptorPathSegment],
) -> bool {
    for (left, right) in left.iter().zip(right) {
        if left == right {
            continue;
        }
        if let (DescriptorPathSegment::Field(a), DescriptorPathSegment::Field(b)) = (left, right) {
            return fields.intersects(*a, *b);
        }
        match (*left, *right) {
            (
                DescriptorPathSegment::FixedRange { start: a, end: b },
                DescriptorPathSegment::FixedRange { start: c, end: d },
            ) => return a >= b || c >= d || a < d && c < b,
            (
                DescriptorPathSegment::FixedRange { start, end },
                DescriptorPathSegment::FixedIndex(index),
            )
            | (
                DescriptorPathSegment::FixedIndex(index),
                DescriptorPathSegment::FixedRange { start, end },
            ) => return start >= end || (start..end).contains(&index),
            _ => {}
        }
        // Two indices into the same array may select the same element, so keep
        // comparing deeper projections inside that shared element type.
        if matches!(
            (left, right),
            (
                DescriptorPathSegment::RuntimeIndex { .. } | DescriptorPathSegment::AnyElement,
                DescriptorPathSegment::FixedIndex(_)
                    | DescriptorPathSegment::RuntimeIndex { .. }
                    | DescriptorPathSegment::AnyElement
            ) | (
                DescriptorPathSegment::FixedIndex(_),
                DescriptorPathSegment::RuntimeIndex { .. } | DescriptorPathSegment::AnyElement
            )
        ) {
            continue;
        }
        // A view's extent is metadata in its descriptor, and its elements
        // are payload the descriptor permits access to: writing one never
        // changes the other.
        return !matches!(
            (left, right),
            (
                DescriptorPathSegment::FixedIndex(_),
                DescriptorPathSegment::FixedIndex(_)
            ) | (
                DescriptorPathSegment::Extent,
                DescriptorPathSegment::FixedIndex(_) | DescriptorPathSegment::RuntimeIndex { .. }
            ) | (
                DescriptorPathSegment::FixedIndex(_) | DescriptorPathSegment::RuntimeIndex { .. },
                DescriptorPathSegment::Extent
            )
        );
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{StructuralFieldId, ValueId};

    #[test]
    fn an_extent_is_disjoint_from_the_elements_it_bounds() {
        let runtime = DescriptorPathSegment::RuntimeIndex {
            selector: ValueId::new(1).unwrap(),
        };
        let extent = [DescriptorPathSegment::Extent];
        for element in [DescriptorPathSegment::FixedIndex(0), runtime] {
            assert!(!may_overlap(
                &Default::default(),
                &extent,
                std::slice::from_ref(&element)
            ));
            assert!(!may_overlap(
                &Default::default(),
                std::slice::from_ref(&element),
                &extent
            ));
        }
    }

    #[test]
    fn an_extent_overlaps_itself_and_the_descriptor_holding_it() {
        let extent = [DescriptorPathSegment::Extent];
        assert!(may_overlap(&Default::default(), &extent, &extent));
        assert!(may_overlap(&Default::default(), &extent, &[]));
        assert!(may_overlap(&Default::default(), &[], &extent));
        assert!(may_overlap(
            &Default::default(),
            &extent,
            &[DescriptorPathSegment::UnknownContents]
        ));
    }

    #[test]
    fn fields_are_disjoint_only_when_their_windows_start_at_the_same_place() {
        use DescriptorPathSegment::{Field, FixedIndex, FixedRange};
        let first = Field(StructuralFieldId::new(1).unwrap());
        let second = Field(StructuralFieldId::new(2).unwrap());
        let selected = FixedRange { start: 1, end: 6 };
        let fields = Default::default();
        let overlaps =
            |other: &[DescriptorPathSegment]| may_overlap(&fields, &[selected, first], other);
        assert!(!overlaps(&[selected, second]));
        assert!(overlaps(&[FixedRange { start: 0, end: 5 }, second]));
        assert!(!overlaps(&[FixedRange { start: 6, end: 7 }, first]));
        assert!(overlaps(&[FixedIndex(1)]));
        assert!(overlaps(&[FixedIndex(5)]));
        assert!(!overlaps(&[FixedIndex(0)]));
        assert!(!overlaps(&[FixedIndex(6)]));
    }

    #[test]
    fn runtime_indexed_sibling_fields_do_not_overlap() {
        let i = DescriptorPathSegment::RuntimeIndex {
            selector: ValueId::new(1).unwrap(),
        };
        let j = DescriptorPathSegment::RuntimeIndex {
            selector: ValueId::new(2).unwrap(),
        };
        let left = DescriptorPathSegment::Field(StructuralFieldId::new(1).unwrap());
        let right = DescriptorPathSegment::Field(StructuralFieldId::new(2).unwrap());
        assert!(!may_overlap(&Default::default(), &[i, left], &[j, right]));
        assert!(!may_overlap(
            &Default::default(),
            &[i, left],
            &[DescriptorPathSegment::FixedIndex(0), right]
        ));
        assert!(may_overlap(&Default::default(), &[i, left], &[j, left]));
        assert!(may_overlap(&Default::default(), &[i, left], &[j]));
    }
}
