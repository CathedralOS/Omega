// Support module for `tables`: represents exact projected storage places
// (`PlaceRow`) and write outcomes (`Content`), interned by `(parent, segment)`
// so equal paths share one `ExactPlaceId`. Note that unequal IDs are not
// necessarily disjoint — overlap (root vs. child, or `FixedIndex(3)` vs. a
// `RuntimeIndex` whose selector equals 3) is decided by the checker from
// parent links and value knowledge.

use arena::IdTable;
use semantic_vocabulary::{MachineId, PlaceId, ValueId};

use crate::ExactPlaceId;

/// Compact child list for one projected place: zero heap allocations for leaf
/// places (0 children) and single-field places (1 child), falling back to a
/// boxed sorted `Vec` only when a place has 2+ projected children.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub enum Children {
    #[default]
    Empty,
    One(ExactPlaceId),
    Many(std::sync::Arc<Vec<ExactPlaceId>>),
}

impl Children {
    pub const fn new() -> Self {
        Self::Empty
    }

    pub fn as_slice(&self) -> &[ExactPlaceId] {
        match self {
            Self::Empty => &[],
            Self::One(child) => std::slice::from_ref(child),
            Self::Many(children) => children.as_slice(),
        }
    }

    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    pub fn insert(&mut self, index: usize, child: ExactPlaceId) {
        match self {
            Self::Empty => {
                assert_eq!(index, 0, "insert index out of bounds for empty Children");
                *self = Self::One(child);
            }
            Self::One(existing) => {
                let existing = *existing;
                let mut vec = Vec::with_capacity(4);
                if index == 0 {
                    vec.push(child);
                    vec.push(existing);
                } else {
                    assert_eq!(
                        index, 1,
                        "insert index out of bounds for single-child Children"
                    );
                    vec.push(existing);
                    vec.push(child);
                }
                *self = Self::Many(std::sync::Arc::new(vec));
            }
            Self::Many(children) => {
                let children = std::sync::Arc::make_mut(children);
                let end = children.len();
                children.push(child);
                if index < end {
                    children[index..].rotate_right(1);
                }
            }
        }
    }

    pub fn compact(&mut self) {
        if let Self::Many(children) = self
            && let Some(children) = std::sync::Arc::get_mut(children)
        {
            let len = children.len();
            let cap = children.capacity();
            if cap >= 8 && cap > len + len / 8 {
                children.shrink_to_fit();
            }
        }
    }
}

impl std::ops::Deref for Children {
    type Target = [ExactPlaceId];

    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl std::ops::DerefMut for Children {
    fn deref_mut(&mut self) -> &mut Self::Target {
        match self {
            Self::Empty => &mut [],
            Self::One(child) => std::slice::from_mut(child),
            Self::Many(children) => std::sync::Arc::make_mut(children).as_mut_slice(),
        }
    }
}

impl<'a> IntoIterator for &'a Children {
    type Item = &'a ExactPlaceId;
    type IntoIter = std::slice::Iter<'a, ExactPlaceId>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl<const N: usize> PartialEq<[ExactPlaceId; N]> for Children {
    fn eq(&self, other: &[ExactPlaceId; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

/// One exact place. `AGENTS.md` framing rule 3: "Track facts, loans, and
/// restoration obligations at the exact projected place (`root.field` or case
/// variant payload)".
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PlaceRow {
    pub origin: PlaceOrigin,
    /// Child identities, ordered by the segment in each child's origin.
    pub children: Children,
}

impl PlaceRow {
    #[inline]
    fn child_position_in_table(
        &self,
        places: &IdTable<ExactPlaceId, PlaceRow>,
        segment: Segment,
    ) -> Result<usize, usize> {
        let slice = self.children.as_slice();
        let Some(&last) = slice.last() else {
            return Err(0);
        };
        let last_segment = match places.get(last).map(|row| row.origin) {
            Some(PlaceOrigin::Projection { segment, .. }) => Some(segment),
            _ => None,
        };
        // Fast path for sequential projections (e.g. array elements `0..N` or
        // fields in declaration order): check the tail before binary searching.
        match last_segment.cmp(&Some(segment)) {
            std::cmp::Ordering::Less => return Err(slice.len()),
            std::cmp::Ordering::Equal => return Ok(slice.len() - 1),
            std::cmp::Ordering::Greater => {}
        }
        if slice.len() == 1 {
            return Err(0);
        }
        if slice.len() == 2 {
            let first_segment = match places.get(slice[0]).map(|row| row.origin) {
                Some(PlaceOrigin::Projection { segment, .. }) => Some(segment),
                _ => None,
            };
            return match first_segment.cmp(&Some(segment)) {
                std::cmp::Ordering::Less => Err(1),
                std::cmp::Ordering::Equal => Ok(0),
                std::cmp::Ordering::Greater => Err(0),
            };
        }
        slice[..slice.len() - 1].binary_search_by_key(&Some(segment), |child| {
            match places.get(*child)?.origin {
                PlaceOrigin::Projection { segment, .. } => Some(segment),
                PlaceOrigin::Root(_) => None,
            }
        })
    }

    fn child_position(
        &self,
        places: &IdTable<ExactPlaceId, PlaceRow>,
        segment: Segment,
    ) -> Result<usize, usize> {
        self.child_position_in_table(places, segment)
    }

    pub fn child(
        &self,
        places: &IdTable<ExactPlaceId, PlaceRow>,
        segment: Segment,
    ) -> Option<ExactPlaceId> {
        self.child_position(places, segment)
            .ok()
            .map(|position| self.children[position])
    }
}

/// Invariant: a projection's `parent` was minted before it, so every parent
/// chain ends at a root and contains no cycle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PlaceOrigin {
    /// A root storage place of the lowered form: a parameter, named local,
    /// call result or block parameter. `wiki/spec/terminal-psi/ownership.md`:
    /// "Parameter, named-local, and call-result roots retain distinct
    /// establishment identities."
    Root(PlaceId),
    /// The place reached from `parent` by one segment.
    Projection {
        parent: ExactPlaceId,
        segment: Segment,
    },
}

// Storage analysis and checking must retain the same resolved field IDs,
// captured selectors and representation views. The representation owns them.
pub use terminal_psi::ResolvedStructuralPathSegment as Segment;

/// A dynamic projection can name entry contents only when its selector is
/// already bound at the same entry as its structural root.
pub fn entry_snapshot_segment(
    segment: Segment,
    owner: semantic_vocabulary::StructuralPlaceKind,
    values: &crate::MachineValues,
) -> bool {
    use crate::values::ValueOrigin;
    use semantic_vocabulary::StructuralPlaceKind;
    if let Segment::RuntimeIndex { selector } = segment {
        return values.get(selector).is_some_and(|value| {
            value.scalar_type.as_integer().is_some()
                && match (value.origin, owner) {
                    (ValueOrigin::MachineParameter { .. }, _) => true,
                    (
                        ValueOrigin::BlockParameter { block, .. },
                        StructuralPlaceKind::BlockParameter {
                            block: root_block, ..
                        },
                    ) => block == root_block,
                    _ => false,
                }
        });
    }
    matches!(owner, StructuralPlaceKind::Parameter { .. })
        || matches!(
            segment,
            Segment::Field(_)
                | Segment::Case(_)
                | Segment::FixedIndex(_)
                | Segment::Referent
                | Segment::Extent
        )
}

/// What a place holds after a write.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Content {
    /// Exactly this scalar value.
    Value(ValueId),
    /// New contents with no known value identity, for the place and
    /// everything beneath it: an unknown or conservative write frame.
    /// dependent_values.md: "An unrepresentable origin or incomplete
    /// recursive summary uses the conservative ownership ceiling, never an
    /// empty write set."
    Overwritten,
    /// No valid contents: an owned move transferred this region's value.
    /// `wiki/spec/language/ownership.md`: "Zero-filled or stale bytes do not
    /// fill the hole." A borrowed-storage extraction additionally carries
    /// restoration debt (`obligations::ObligationKind::RestorationWindow`);
    /// an ordinary owned transfer ends its source value.
    Vacated,
}

/// Calls can reveal a more precise written field after every body is lowered.
/// Use the same interning owner as the original storage producer, so adding
/// that projection cannot give one place two identities. Lookups preserve the
/// shared geometry until an entry needs to insert a new projection.
pub fn intern_projection(
    machine: MachineId,
    places: &mut super::CheckingRows<ExactPlaceId, PlaceRow>,
    parent: ExactPlaceId,
    segment: Segment,
) -> crate::Checked<ExactPlaceId> {
    let missing = || crate::Refusal {
        reason: crate::RefusalReason::ForeignIdentity,
        site: crate::RefusalSite::Machine(machine, crate::Construct::Place(parent)),
        source_span: None,
        detail: Box::from("place is past the end of this machine"),
        obligation: None,
    };
    if let Some(table) = places.get_mut_if_unique() {
        let row = table.get(parent).ok_or_else(missing)?;
        return match row.child_position_in_table(table, segment) {
            Ok(position) => Ok(row.children[position]),
            Err(position) => {
                let child = table.push(PlaceRow {
                    origin: PlaceOrigin::Projection { parent, segment },
                    children: Children::Empty,
                });
                let children = &mut table.get_mut(parent).ok_or_else(missing)?.children;
                children.insert(position, child);
                Ok(child)
            }
        };
    }
    let row = places.get(parent).ok_or_else(missing)?;
    match row.child_position(places, segment) {
        Ok(position) => Ok(row.children[position]),
        Err(position) => {
            let child = places.push(PlaceRow {
                origin: PlaceOrigin::Projection { parent, segment },
                children: Children::Empty,
            });
            let children = &mut places.get_mut(parent).ok_or_else(missing)?.children;
            children.insert(position, child);
            Ok(child)
        }
    }
}

/// Release the spare capacity of a freshly grown table before the checker retains it.
pub fn compact_projection_storage(places: &mut super::CheckingRows<ExactPlaceId, PlaceRow>) {
    places.compact();
    if let Some(table) = places.get_mut_if_unique() {
        for (_, row) in table.iter_mut() {
            row.children.compact();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::StructuralFieldId;

    #[test]
    fn full_array_keeps_place_ids_and_order_after_compaction() {
        use arena::NumericId;

        let mut places = crate::CheckingRows::default();
        let root = places.push(PlaceRow {
            origin: PlaceOrigin::Root(PlaceId::new(1).unwrap()),
            children: Children::Empty,
        });
        let machine = MachineId::new(1).unwrap();
        let field = Segment::Field(StructuralFieldId::new(1).unwrap());
        for index in 0..4096 {
            let element =
                intern_projection(machine, &mut places, root, Segment::FixedIndex(index)).unwrap();
            let leaf = intern_projection(machine, &mut places, element, field).unwrap();
            assert_eq!(leaf.get(), 3 + index * 2);
        }
        compact_projection_storage(&mut places);
        for index in 0..4096 {
            let element =
                intern_projection(machine, &mut places, root, Segment::FixedIndex(index)).unwrap();
            let leaf = intern_projection(machine, &mut places, element, field).unwrap();
            assert_eq!((element.get(), leaf.get()), (2 + index * 2, 3 + index * 2));
            assert_eq!(places.get(root).unwrap().children[index as usize], element);
            assert!(matches!(
                places.get(element).unwrap().children,
                Children::One(only) if only == leaf
            ));
        }
        let additional = intern_projection(machine, &mut places, root, Segment::Extent).unwrap();
        assert_eq!(additional.get(), 8194);
    }

    #[test]
    fn children_are_interned_once_per_segment_by_binary_search() {
        let field = |raw| Segment::Field(StructuralFieldId::new(raw).unwrap());
        let mut places = crate::CheckingRows::default();
        let root = places.push(PlaceRow {
            origin: PlaceOrigin::Root(PlaceId::new(1).unwrap()),
            children: Children::Empty,
        });
        let machine = MachineId::new(1).unwrap();
        let children =
            [3, 1, 2].map(|raw| intern_projection(machine, &mut places, root, field(raw)).unwrap());
        let row = places.get(root).unwrap();
        assert_eq!(row.children, [children[1], children[2], children[0]]);
        assert_eq!(row.child(&places, field(2)), Some(children[2]));
        assert_eq!(row.child(&places, field(4)), None);
        assert_eq!(
            intern_projection(machine, &mut places, root, field(2)).unwrap(),
            children[2]
        );
        assert_eq!(places.len(), 4);
    }
}
