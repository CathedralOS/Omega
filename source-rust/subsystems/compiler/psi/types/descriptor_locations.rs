// Root+path `DescriptorLocation` storage addresses, canonical path conversion, containment/transport, and `may_overlap` aliasing checks.

//! The stored place and path of a descriptor at a specific position in a Psi machine.

use semantic_vocabulary::{BlockId, CanonicalStructuralPathSegment, PlaceId};

pub type DescriptorPosition = (BlockId, u32);

#[derive(Clone, Debug, Eq)]
pub struct DescriptorLocation<Root = PlaceId, Segment = DescriptorPathSegment> {
    pub root: Root,
    pub path: Vec<Segment>,
}

impl<Root: std::hash::Hash, Segment: std::hash::Hash> std::hash::Hash
    for DescriptorLocation<Root, Segment>
{
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.root.hash(state);
        self.path.hash(state);
    }
}

impl<Root: PartialEq, Segment: PartialEq> PartialEq for DescriptorLocation<Root, Segment> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.root == other.root
            && (self.path.is_empty() && other.path.is_empty() || self.path == other.path)
    }
}

impl<Root: Ord, Segment: Ord> PartialOrd for DescriptorLocation<Root, Segment> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<Root: Ord, Segment: Ord> Ord for DescriptorLocation<Root, Segment> {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.root.cmp(&other.root).then_with(|| {
            if self.path.is_empty() || other.path.is_empty() {
                self.path.len().cmp(&other.path.len())
            } else {
                self.path.cmp(&other.path)
            }
        })
    }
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

    #[inline]
    pub fn overlaps(&self, other: &Self) -> bool {
        self.root == other.root && may_overlap(&Default::default(), &self.path, &other.path)
    }
}

impl<Root, Segment> DescriptorLocation<Root, Segment> {
    #[inline]
    pub const fn whole(root: Root) -> Self {
        Self {
            root,
            path: Vec::new(),
        }
    }
}

impl<Root: PartialEq, Segment: PartialEq> DescriptorLocation<Root, Segment> {
    #[inline]
    pub fn contains(&self, other: &Self) -> bool {
        self.root == other.root
            && (self.path.is_empty()
                || (other.path.len() >= self.path.len()
                    && other.path[..self.path.len()] == self.path[..]))
    }
}

impl<Root: Clone + PartialEq, Segment: Clone + PartialEq> DescriptorLocation<Root, Segment> {
    #[inline]
    pub fn transported(&self, source: &Self, destination: &Self) -> Option<Self> {
        if !source.contains(self) {
            return None;
        }
        let suffix = &self.path[source.path.len()..];
        let mut path = Vec::with_capacity(destination.path.len() + suffix.len());
        path.extend_from_slice(&destination.path);
        path.extend_from_slice(suffix);
        Some(Self {
            root: destination.root.clone(),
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
        if let (
            DescriptorPathSegment::Field(left_field),
            DescriptorPathSegment::Field(right_field),
        ) = (left, right)
        {
            return fields.intersects(*left_field, *right_field);
        }
        match (*left, *right) {
            // Empty or inverted ranges (`start >= end`) fail closed as overlapping.
            (
                DescriptorPathSegment::FixedRange {
                    start: left_start,
                    end: left_end,
                },
                DescriptorPathSegment::FixedRange {
                    start: right_start,
                    end: right_end,
                },
            ) => {
                return left_start >= left_end
                    || right_start >= right_end
                    || left_start < right_end && right_start < left_end;
            }
            (
                DescriptorPathSegment::FixedRange { start, end },
                DescriptorPathSegment::FixedIndex(index),
            )
            | (
                DescriptorPathSegment::FixedIndex(index),
                DescriptorPathSegment::FixedRange { start, end },
            ) => return start >= end || (start..end).contains(&index),
            (
                DescriptorPathSegment::Field(..)
                | DescriptorPathSegment::Case(..)
                | DescriptorPathSegment::FixedIndex(..)
                | DescriptorPathSegment::FixedRange { .. }
                | DescriptorPathSegment::RuntimeIndex { .. }
                | DescriptorPathSegment::Extent
                | DescriptorPathSegment::RepresentationView { .. }
                | DescriptorPathSegment::Referent
                | DescriptorPathSegment::AnyElement
                | DescriptorPathSegment::UnknownContents,
                DescriptorPathSegment::Field(..)
                | DescriptorPathSegment::Case(..)
                | DescriptorPathSegment::FixedIndex(..)
                | DescriptorPathSegment::FixedRange { .. }
                | DescriptorPathSegment::RuntimeIndex { .. }
                | DescriptorPathSegment::Extent
                | DescriptorPathSegment::RepresentationView { .. }
                | DescriptorPathSegment::Referent
                | DescriptorPathSegment::AnyElement
                | DescriptorPathSegment::UnknownContents,
            ) => {}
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

    #[test]
    fn resolved_path_segment_and_location_ordering_and_containment_are_exact() {
        use semantic_vocabulary::{ScalarType, StructuralCaseId, StructuralTypeId};
        let ordered = [
            DescriptorPathSegment::Field(StructuralFieldId::new(1).unwrap()),
            DescriptorPathSegment::Field(StructuralFieldId::new(2).unwrap()),
            DescriptorPathSegment::Case(StructuralCaseId::new(1).unwrap()),
            DescriptorPathSegment::Case(StructuralCaseId::new(2).unwrap()),
            DescriptorPathSegment::FixedIndex(0),
            DescriptorPathSegment::FixedIndex(1),
            DescriptorPathSegment::FixedRange { start: 0, end: 1 },
            DescriptorPathSegment::FixedRange { start: 0, end: 2 },
            DescriptorPathSegment::FixedRange { start: 1, end: 2 },
            DescriptorPathSegment::RuntimeIndex {
                selector: ValueId::new(1).unwrap(),
            },
            DescriptorPathSegment::RuntimeIndex {
                selector: ValueId::new(2).unwrap(),
            },
            DescriptorPathSegment::Extent,
            DescriptorPathSegment::RepresentationView {
                structural_type: StructuralTypeId::new(1).unwrap(),
                stored_scalar: None,
            },
            DescriptorPathSegment::RepresentationView {
                structural_type: StructuralTypeId::new(1).unwrap(),
                stored_scalar: Some(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            },
            DescriptorPathSegment::Referent,
            DescriptorPathSegment::AnyElement,
            DescriptorPathSegment::UnknownContents,
        ];
        for (i, left) in ordered.iter().enumerate() {
            for (j, right) in ordered.iter().enumerate() {
                assert_eq!(left.cmp(right), i.cmp(&j));
                assert_eq!(left.partial_cmp(right), Some(i.cmp(&j)));
                assert_eq!(left == right, i == j);
            }
        }
        let place_1 = PlaceId::new(1).unwrap();
        let place_2 = PlaceId::new(2).unwrap();
        let whole1 = DescriptorLocation::whole(place_1);
        let field1 = DescriptorLocation {
            root: place_1,
            path: vec![ordered[0]],
        };
        let deep1 = DescriptorLocation {
            root: place_1,
            path: vec![ordered[0], ordered[1]],
        };
        let whole2 = DescriptorLocation::whole(place_2);
        assert!(whole1 < field1 && field1 < deep1 && deep1 < whole2);
        assert!(whole1.contains(&whole1));
        assert!(whole1.contains(&field1));
        assert!(whole1.contains(&deep1));
        assert!(field1.contains(&deep1));
        assert!(!deep1.contains(&field1));
        assert!(!field1.contains(&whole1));
        assert!(!whole1.contains(&whole2));
    }
}
