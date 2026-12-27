//! Exact place rows during construction and after lowering. The compact
//! form stores the child lists back to back, with one copy of each segment.
//! Lookup returns the same origin and ordered child slice in either form.
use super::bindings::{Children, PlaceOrigin, PlaceRow, Segment};
use super::indices::Indices;
use super::{Checked, Construct, ExactPlaceId, MachineId, checked_row};
use arena::{IdTable, NumericId};
use semantic_vocabulary::PlaceId;
use std::sync::{Arc, OnceLock};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Geometry {
    Open(IdTable<ExactPlaceId, PlaceRow>),
    // One dispatch for both columns. A large root ID can widen only the
    // nodes, and a large leaf ID can widen only the child list.
    Narrow(Compact<u16, u16>),
    Wide(Compact<u32, u32>),
    WideNodes(Compact<u32, u16>),
    WideChildren(Compact<u16, u32>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct Compact<Node, Child> {
    // Parent (zero for a root), segment index or root ID, and
    // offset in the flat list of child identities.
    nodes: Box<[[Node; 3]]>,
    labels: Vec<Segment>,
    children: Box<[[Child; 1]]>,
}

#[derive(Debug, Clone)]
pub struct PlaceRows(pub(super) Arc<Geometry>);

impl std::hash::Hash for PlaceRows {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.len().hash(state);
        for (id, view) in self.iter() {
            id.hash(state);
            view.hash(state);
        }
    }
}

impl Default for PlaceRows {
    fn default() -> Self {
        static EMPTY: OnceLock<Arc<Geometry>> = OnceLock::new();
        Self(Arc::clone(EMPTY.get_or_init(|| {
            Arc::new(Geometry::Open(IdTable::default()))
        })))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PlaceView<'rows> {
    pub origin: PlaceOrigin,
    pub children: ChildIds<'rows>,
}

#[derive(Debug, Clone, Copy)]
pub enum ChildIds<'rows> {
    Open(&'rows [ExactPlaceId]),
    Narrow(&'rows [[u16; 1]]),
    Wide(&'rows [[u32; 1]]),
}

impl ChildIds<'_> {
    fn len(self) -> usize {
        match self {
            Self::Open(rows) => rows.len(),
            Self::Narrow(rows) => rows.len(),
            Self::Wide(rows) => rows.len(),
        }
    }

    fn at(self, slot: usize) -> ExactPlaceId {
        match self {
            Self::Open(rows) => rows[slot],
            Self::Narrow(rows) => compact_id(rows[slot]),
            Self::Wide(rows) => compact_id(rows[slot]),
        }
    }

    pub fn iter(self) -> impl ExactSizeIterator<Item = ExactPlaceId> {
        (0..self.len()).map(move |slot| self.at(slot))
    }

    fn find<'places>(
        self,
        segment: Segment,
        segment_of: impl Fn(ExactPlaceId) -> Option<&'places Segment>,
    ) -> Option<ExactPlaceId> {
        match self {
            Self::Open(rows) => search(rows, segment, |child| child, segment_of),
            Self::Narrow(rows) => search(rows, segment, compact_id, segment_of),
            Self::Wide(rows) => search(rows, segment, compact_id, segment_of),
        }
    }
}

impl PartialEq for ChildIds<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}

impl Eq for ChildIds<'_> {}

impl std::hash::Hash for ChildIds<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.len().hash(state);
        for child in self.iter() {
            child.hash(state);
        }
    }
}

#[inline]
fn compact_id([raw]: [impl Into<u64>; 1]) -> ExactPlaceId {
    ExactPlaceId::new(raw.into()).expect("child ID")
}

fn search<'places, Child: Copy>(
    children: &[Child],
    segment: Segment,
    decode: impl Fn(Child) -> ExactPlaceId,
    segment_of: impl Fn(ExactPlaceId) -> Option<&'places Segment>,
) -> Option<ExactPlaceId> {
    let (mut start, mut end) = (0, children.len());
    while start < end {
        let middle = start + (end - start) / 2;
        let child = decode(children[middle]);
        match segment_of(child)?.cmp(&segment) {
            std::cmp::Ordering::Equal => return Some(child),
            std::cmp::Ordering::Less => start = middle + 1,
            std::cmp::Ordering::Greater => end = middle,
        }
    }
    None
}

impl PlaceView<'_> {
    pub fn child(&self, places: &PlaceRows, segment: Segment) -> Option<ExactPlaceId> {
        // A view can be queried against another table. Select both layouts
        // outside the search and reject missing or non-projected children.
        match places.0.as_ref() {
            Geometry::Open(table) => {
                self.children
                    .find(segment, |child| match &table.get(child)?.origin {
                        PlaceOrigin::Projection { segment, .. } => Some(segment),
                        PlaceOrigin::Root(_) => None,
                    })
            }
            Geometry::Narrow(rows) => rows.child(self.children, segment),
            Geometry::Wide(rows) => rows.child(self.children, segment),
            Geometry::WideNodes(rows) => rows.child(self.children, segment),
            Geometry::WideChildren(rows) => rows.child(self.children, segment),
        }
    }
}

impl<Node: Copy + Into<u32>, Child> Compact<Node, Child> {
    fn child(&self, children: ChildIds<'_>, segment: Segment) -> Option<ExactPlaceId> {
        children.find(segment, |child| {
            let &[parent, label, _] = self.nodes.get(usize::try_from(child.get() - 1).ok()?)?;
            if parent.into() == 0 {
                return None;
            }
            Some(&self.labels[label.into() as usize])
        })
    }

    #[inline]
    fn get<'rows>(
        &'rows self,
        slot: usize,
        child_ids: impl FnOnce(&'rows [[Child; 1]]) -> ChildIds<'rows>,
    ) -> Option<PlaceView<'rows>> {
        let &[parent, label, first_child] = self.nodes.get(slot)?;
        let end = self
            .nodes
            .get(slot + 1)
            .map_or(self.children.len(), |next| next[2].into() as usize);
        let children = child_ids(&self.children[first_child.into() as usize..end]);
        let label = label.into();
        let origin = match ExactPlaceId::new(u64::from(parent.into())) {
            Some(parent) => PlaceOrigin::Projection {
                parent,
                segment: self.labels[label as usize],
            },
            None => PlaceOrigin::Root(PlaceId::new(u64::from(label)).expect("root ID")),
        };
        Some(PlaceView { origin, children })
    }
}

impl Geometry {
    fn compact(table: &IdTable<ExactPlaceId, PlaceRow>) -> Option<Self> {
        let mut nodes = Vec::with_capacity(table.len());
        let mut labels = Vec::new();
        let mut children = Vec::with_capacity(table.len());
        // Borrow keys from the open rows while interning the retained labels.
        let mut indices =
            std::collections::HashMap::<&Segment, _, arena::BuildIndexHasher>::default();
        for row in table.values() {
            let (parent, label) = match &row.origin {
                PlaceOrigin::Root(root) => (0, u32::try_from(root.get()).ok()?),
                PlaceOrigin::Projection { parent, segment } => {
                    let next = u32::try_from(labels.len()).ok()?;
                    let label = *indices.entry(segment).or_insert_with(|| {
                        labels.push(*segment);
                        next
                    });
                    (u32::try_from(parent.get()).ok()?, label)
                }
            };
            nodes.push([parent, label, u32::try_from(children.len()).ok()?]);
            for child in row.children.as_slice() {
                children.push([u32::try_from(child.get()).ok()?]);
            }
        }
        labels.shrink_to_fit();
        Some(match (Indices::new(nodes), Indices::new(children)) {
            (Indices::Narrow(nodes), Indices::Narrow(children)) => Self::Narrow(Compact {
                nodes,
                labels,
                children,
            }),
            (Indices::Wide(nodes), Indices::Wide(children)) => Self::Wide(Compact {
                nodes,
                labels,
                children,
            }),
            (Indices::Wide(nodes), Indices::Narrow(children)) => Self::WideNodes(Compact {
                nodes,
                labels,
                children,
            }),
            (Indices::Narrow(nodes), Indices::Wide(children)) => Self::WideChildren(Compact {
                nodes,
                labels,
                children,
            }),
        })
    }
}

impl PlaceRows {
    #[inline]
    pub fn len(&self) -> usize {
        match self.0.as_ref() {
            Geometry::Open(table) => table.len(),
            Geometry::Narrow(rows) => rows.nodes.len(),
            Geometry::Wide(rows) => rows.nodes.len(),
            Geometry::WideNodes(rows) => rows.nodes.len(),
            Geometry::WideChildren(rows) => rows.nodes.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn keys(&self) -> impl ExactSizeIterator<Item = ExactPlaceId> {
        (0..self.len()).map(|slot| ExactPlaceId::new(slot as u64 + 1).expect("dense place ID"))
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (ExactPlaceId, PlaceView<'_>)> {
        self.keys()
            .map(|id| (id, self.get(id).expect("dense place row")))
    }

    // Let callers that only inspect the origin or children elide the rest
    // of the view, including through checked().
    #[inline(always)]
    pub fn get(&self, id: ExactPlaceId) -> Option<PlaceView<'_>> {
        let slot = usize::try_from(id.get() - 1).ok()?;
        match self.0.as_ref() {
            Geometry::Open(table) => table.get(id).map(|row| PlaceView {
                origin: row.origin,
                children: ChildIds::Open(row.children.as_slice()),
            }),
            Geometry::Narrow(rows) => rows.get(slot, ChildIds::Narrow),
            Geometry::Wide(rows) => rows.get(slot, ChildIds::Wide),
            Geometry::WideNodes(rows) => rows.get(slot, ChildIds::Narrow),
            Geometry::WideChildren(rows) => rows.get(slot, ChildIds::Wide),
        }
    }

    #[inline]
    pub fn checked(
        &self,
        id: ExactPlaceId,
        machine: MachineId,
        concerns: Construct,
    ) -> Checked<PlaceView<'_>> {
        checked_row(self.get(id), machine, concerns)
    }

    pub(super) fn open(&self) -> Option<&IdTable<ExactPlaceId, PlaceRow>> {
        match self.0.as_ref() {
            Geometry::Open(table) => Some(table),
            Geometry::Narrow(_)
            | Geometry::Wide(_)
            | Geometry::WideNodes(_)
            | Geometry::WideChildren(_) => None,
        }
    }

    pub(super) fn edit(&mut self) -> &mut IdTable<ExactPlaceId, PlaceRow> {
        if self.open().is_none() {
            let table = IdTable::from_rows(self.iter().map(|(id, view)| {
                let children = match view.children.len() {
                    0 => Children::Empty,
                    1 => Children::One(view.children.at(0)),
                    _ => Children::Many(Arc::new(view.children.iter().collect())),
                };
                (
                    id,
                    PlaceRow {
                        origin: view.origin,
                        children,
                    },
                )
            }))
            .expect("preserved exact place order");
            self.0 = Arc::new(Geometry::Open(table));
        }
        let Geometry::Open(table) = Arc::make_mut(&mut self.0) else {
            unreachable!("opened above")
        };
        table
    }

    pub fn push(&mut self, row: PlaceRow) -> ExactPlaceId {
        self.edit().push(row)
    }

    pub fn compact(&mut self) {
        let Some(Geometry::Open(table)) = Arc::get_mut(&mut self.0) else {
            return;
        };
        if table.len() >= 128
            && let Some(compact) = Geometry::compact(table)
        {
            self.0 = Arc::new(compact);
            return;
        }
        if table.capacity() >= 16 && table.capacity() > table.len() + table.len() / 8 {
            table.shrink_to_fit();
        }
        for (_, row) in table.iter_mut() {
            row.children.compact();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bindings::intern_projection;
    use std::hash::BuildHasher;

    #[test]
    fn compact_lookups_preserve_order_and_identity_across_index_widths() {
        let machine = MachineId::new(1).unwrap();
        // The last projection crosses the child-ID boundary independently
        // of whether any root ID needs more than 16 bits.
        for root_count in [125, u64::from(u16::MAX) - 2] {
            for first_root in [1, u64::from(u16::MAX) + 1] {
                let mut places = PlaceRows::default();
                for offset in 0..root_count {
                    places.push(PlaceRow {
                        origin: PlaceOrigin::Root(PlaceId::new(first_root + offset).unwrap()),
                        children: Children::Empty,
                    });
                }
                let root = ExactPlaceId::new(1).unwrap();
                let [last, first, middle] = [6, 2, 4].map(|index| {
                    intern_projection(machine, &mut places, root, Segment::FixedIndex(index))
                        .unwrap()
                });
                let open = PlaceRows(Arc::new(places.0.as_ref().clone()));
                places.compact();
                assert!(places.open().is_none());
                assert!(open.iter().eq(places.iter()));
                assert_eq!(
                    arena::BuildIndexHasher.hash_one(&open),
                    arena::BuildIndexHasher.hash_one(&places)
                );
                let view = places
                    .checked(root, machine, Construct::Place(root))
                    .unwrap();
                assert!(view.children.iter().eq([first, middle, last]));
                for table in [&open, &places] {
                    for (index, expected) in [
                        (1, None),
                        (2, Some(first)),
                        (3, None),
                        (4, Some(middle)),
                        (6, Some(last)),
                        (7, None),
                    ] {
                        assert_eq!(view.child(table, Segment::FixedIndex(index)), expected);
                    }
                }
                let foreign = ExactPlaceId::new(u64::MAX).unwrap();
                assert!(places.get(foreign).is_none());
                let concerns = Construct::Place(root);
                let refusal = places.checked(foreign, machine, concerns).unwrap_err();
                assert_eq!(refusal.reason, crate::RefusalReason::ForeignIdentity);
                assert_eq!(refusal.site.in_machine(), Some((machine, concerns)));
            }
        }
    }
}
