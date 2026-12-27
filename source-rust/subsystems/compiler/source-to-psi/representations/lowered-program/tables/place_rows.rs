//! Exact place rows during construction and after lowering. The compact
//! form stores the child lists back to back, with one copy of each segment.
//! Lookup returns the same origin and ordered child slice in either form.
use super::bindings::{Children, PlaceOrigin, PlaceRow, Segment};
use super::{Checked, Construct, ExactPlaceId, MachineId, checked_row};
use arena::{IdTable, NumericId};
use semantic_vocabulary::PlaceId;
use std::sync::{Arc, OnceLock};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct Node {
    parent: u32, // Zero for a root.
    label: u32,  // Root ID or segment index.
    first_child: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Geometry {
    Open(IdTable<ExactPlaceId, PlaceRow>),
    Compact {
        nodes: Vec<Node>,
        labels: Vec<Segment>,
        children: Vec<ExactPlaceId>,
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
    pub children: &'rows [ExactPlaceId],
}

impl PlaceView<'_> {
    pub fn child(&self, places: &PlaceRows, segment: Segment) -> Option<ExactPlaceId> {
        let position = self
            .children
            .binary_search_by_key(&Some(segment), |child| match places.get(*child)?.origin {
                PlaceOrigin::Projection { segment, .. } => Some(segment),
                PlaceOrigin::Root(_) => None,
            })
            .ok()?;
        Some(self.children[position])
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
            nodes.push(Node {
                parent,
                label,
                first_child: u32::try_from(children.len()).ok()?,
            });
            children.extend_from_slice(row.children.as_slice());
        }
        labels.shrink_to_fit();
        Some(Self::Compact {
            nodes,
            labels,
            children,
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
                children: row.children.as_slice(),
            }),
            Geometry::Compact {
                nodes,
                labels,
                children,
            } => {
                let slot = usize::try_from(id.get() - 1).ok()?;
                let node = nodes.get(slot)?;
                let origin = match ExactPlaceId::new(u64::from(node.parent)) {
                    Some(parent) => PlaceOrigin::Projection {
                        parent,
                        segment: labels[node.label as usize],
                    },
                    None => {
                        PlaceOrigin::Root(PlaceId::new(u64::from(node.label)).expect("root ID"))
                    }
                };
                let end = nodes
                    .get(slot + 1)
                    .map_or(children.len(), |next| next.first_child as usize);
                Some(PlaceView {
                    origin,
                    children: &children[node.first_child as usize..end],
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
                let children = match view.children {
                    [] => Children::Empty,
                    [only] => Children::One(*only),
                    many => Children::Many(Arc::new(many.to_vec())),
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
