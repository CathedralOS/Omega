//! Exact place rows during construction and after lowering. The compact
//! form stores the child lists back to back, with one copy of each segment.
//! Lookup returns the same origin and ordered child slice in either form.
use super::bindings::{Children, PlaceOrigin, PlaceRow, Segment};
use super::{Checked, Construct, ExactPlaceId, MachineId, checked_row};
use arena::{IdTable, NumericId};
use semantic_vocabulary::PlaceId;
use std::sync::{Arc, OnceLock};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Geometry {
    Open(IdTable<ExactPlaceId, PlaceRow>),
    Compact {
        // Parent (zero for a root), segment index or root ID, and
        // offset in the flat list of child identities.
        nodes: super::indices::Indices<3>,
        labels: Vec<Segment>,
        children: super::indices::Indices<1>,
    },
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
            Self::Narrow(rows) => ExactPlaceId::new(u64::from(rows[slot][0])).expect("child ID"),
            Self::Wide(rows) => ExactPlaceId::new(u64::from(rows[slot][0])).expect("child ID"),
        }
    }

    pub fn iter(self) -> impl ExactSizeIterator<Item = ExactPlaceId> {
        (0..self.len()).map(move |slot| self.at(slot))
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

impl PlaceView<'_> {
    pub fn child(&self, places: &PlaceRows, segment: Segment) -> Option<ExactPlaceId> {
        let (mut start, mut end) = (0, self.children.len());
        while start < end {
            let middle = start + (end - start) / 2;
            let child = self.children.at(middle);
            let PlaceOrigin::Projection { segment: found, .. } = places.get(child)?.origin else {
                return None;
            };
            match found.cmp(&segment) {
                std::cmp::Ordering::Equal => return Some(child),
                std::cmp::Ordering::Less => start = middle + 1,
                std::cmp::Ordering::Greater => end = middle,
            }
        }
        None
    }
}

impl Geometry {
    fn compact(table: &IdTable<ExactPlaceId, PlaceRow>) -> Option<Self> {
        let mut nodes = Vec::with_capacity(table.len());
        let mut labels = Vec::new();
        let mut children = Vec::with_capacity(table.len());
        let mut indices = std::collections::HashMap::<_, _, arena::BuildIndexHasher>::default();
        for row in table.values() {
            let (parent, label) = match row.origin {
                PlaceOrigin::Root(root) => (0, u32::try_from(root.get()).ok()?),
                PlaceOrigin::Projection { parent, segment } => {
                    let next = u32::try_from(labels.len()).ok()?;
                    let label = *indices.entry(segment).or_insert_with(|| {
                        labels.push(segment);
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
        Some(Self::Compact {
            nodes: super::indices::Indices::new(nodes),
            labels,
            children: super::indices::Indices::new(children),
        })
    }
}

impl PlaceRows {
    pub fn len(&self) -> usize {
        match self.0.as_ref() {
            Geometry::Open(table) => table.len(),
            Geometry::Compact { nodes, .. } => nodes.len(),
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

    #[inline]
    pub fn get(&self, id: ExactPlaceId) -> Option<PlaceView<'_>> {
        match self.0.as_ref() {
            Geometry::Open(table) => table.get(id).map(|row| PlaceView {
                origin: row.origin,
                children: ChildIds::Open(row.children.as_slice()),
            }),
            Geometry::Compact {
                nodes,
                labels,
                children,
            } => {
                let slot = usize::try_from(id.get() - 1).ok()?;
                let [parent, label, first_child] = nodes.get(slot)?;
                let origin = match ExactPlaceId::new(u64::from(parent)) {
                    Some(parent) => PlaceOrigin::Projection {
                        parent,
                        segment: labels[label as usize],
                    },
                    None => PlaceOrigin::Root(PlaceId::new(u64::from(label)).expect("root ID")),
                };
                let end = nodes
                    .get(slot + 1)
                    .map_or(children.len(), |next| next[2] as usize);
                Some(PlaceView {
                    origin,
                    children: match children {
                        super::indices::Indices::Narrow(rows) => {
                            ChildIds::Narrow(&rows[first_child as usize..end])
                        }
                        super::indices::Indices::Wide(rows) => {
                            ChildIds::Wide(&rows[first_child as usize..end])
                        }
                    },
                })
            }
        }
    }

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
            Geometry::Compact { .. } => None,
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
