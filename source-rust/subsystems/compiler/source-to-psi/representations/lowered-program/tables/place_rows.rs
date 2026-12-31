//! Exact place rows during construction and after lowering. The compact
//! form stores nodes, unique segments, and child lists contiguously inside
//! wave-shared `CompactPlaceSlab` allocations with a single `Arc` indirection.
//! Lookup returns the same origin and ordered child slice in every form.
use super::bindings::{Children, PlaceOrigin, PlaceRow, Segment};
use super::indices::Indices;
use super::{Checked, Construct, ExactPlaceId, MachineId, MachineTables, checked_row};
use arena::{FlatFnvMap, IdTable, NumericId};
use semantic_vocabulary::PlaceId;
use std::sync::Arc;

#[derive(Debug, Clone, Copy)]
struct PackedPlaceEntry {
    node_start: u32,
    node_len: u32,
    label_start: u32,
    label_len: u32,
    child_start: u32,
    child_len: u32,
}

#[derive(Debug)]
pub(super) struct CompactPlaceSlab<Node, Child> {
    entries: Box<[PackedPlaceEntry]>,
    // Parent (zero for a root), segment index or root ID, and machine-local
    // offset in this slice's child list.
    nodes: Box<[[Node; 3]]>,
    labels: Box<[Segment]>,
    children: Box<[[Child; 1]]>,
    wave_packed: bool,
}

impl<Node, Child> CompactPlaceSlab<Node, Child> {
    fn single(
        nodes: Box<[[Node; 3]]>,
        labels: Vec<Segment>,
        children: Box<[[Child; 1]]>,
    ) -> Option<Arc<Self>> {
        let entry = PackedPlaceEntry {
            node_start: 0,
            node_len: u32::try_from(nodes.len()).ok()?,
            label_start: 0,
            label_len: u32::try_from(labels.len()).ok()?,
            child_start: 0,
            child_len: u32::try_from(children.len()).ok()?,
        };
        Some(Arc::new(Self {
            entries: Box::new([entry]),
            nodes,
            labels: labels.into_boxed_slice(),
            children,
            wave_packed: false,
        }))
    }

    #[inline(always)]
    fn entry(&self, entry: u32) -> PackedPlaceEntry {
        self.entries[entry as usize]
    }

    #[inline(always)]
    fn nodes(&self, entry: u32) -> &[[Node; 3]] {
        let entry = self.entry(entry);
        let start = entry.node_start as usize;
        &self.nodes[start..start + entry.node_len as usize]
    }

    #[inline(always)]
    fn labels(&self, entry: u32) -> &[Segment] {
        let entry = self.entry(entry);
        let start = entry.label_start as usize;
        &self.labels[start..start + entry.label_len as usize]
    }

    #[inline(always)]
    fn children(&self, entry: u32) -> &[[Child; 1]] {
        let entry = self.entry(entry);
        let start = entry.child_start as usize;
        &self.children[start..start + entry.child_len as usize]
    }

    #[inline]
    fn identity_key(slab: &Arc<Self>, entry: u32) -> (u64, u64) {
        (Arc::as_ptr(slab) as usize as u64, u64::from(entry))
    }
}

impl<Node: Copy + Into<u32>, Child> CompactPlaceSlab<Node, Child> {
    fn child(&self, entry: u32, children: ChildIds<'_>, segment: Segment) -> Option<ExactPlaceId> {
        let nodes = self.nodes(entry);
        let labels = self.labels(entry);
        children.find(segment, |child| {
            let &[parent, label, _] = nodes.get(usize::try_from(child.get() - 1).ok()?)?;
            if parent.into() == 0 {
                return None;
            }
            Some(&labels[label.into() as usize])
        })
    }

    #[inline(always)]
    fn get<'rows>(
        &'rows self,
        entry: u32,
        slot: usize,
        child_ids: fn(&'rows [[Child; 1]]) -> ChildIds<'rows>,
    ) -> Option<PlaceView<'rows>> {
        let nodes = self.nodes(entry);
        let &[parent, label, first_child] = nodes.get(slot)?;
        let all_children = self.children(entry);
        let end = nodes
            .get(slot + 1)
            .map_or(all_children.len(), |&[_, _, next]| next.into() as usize);
        let children = child_ids(&all_children[first_child.into() as usize..end]);
        let label = label.into();
        let origin = match ExactPlaceId::new(u64::from(parent.into())) {
            Some(parent) => PlaceOrigin::Projection {
                parent,
                segment: self.labels(entry)[label as usize],
            },
            None => PlaceOrigin::Root(PlaceId::new(u64::from(label)).expect("root ID")),
        };
        Some(PlaceView { origin, children })
    }
}

#[derive(Debug, Clone)]
pub(super) enum PlaceRowsRepr {
    Empty,
    Open(Arc<IdTable<ExactPlaceId, PlaceRow>>),
    // Inline `(Arc, u32)` on enum variants lets rustc pack the enum tag into the
    // 4-byte padding next to `entry`, keeping `PlaceRows` at 16 bytes inline.
    Narrow {
        slab: Arc<CompactPlaceSlab<u16, u16>>,
        entry: u32,
    },
    Wide {
        slab: Arc<CompactPlaceSlab<u32, u32>>,
        entry: u32,
    },
    WideNodes {
        slab: Arc<CompactPlaceSlab<u32, u16>>,
        entry: u32,
    },
    WideChildren {
        slab: Arc<CompactPlaceSlab<u16, u32>>,
        entry: u32,
    },
}

#[derive(Debug, Clone)]
pub struct PlaceRows(pub(super) PlaceRowsRepr);

const _: () = assert!(std::mem::size_of::<PlaceRows>() == 16);

impl PartialEq for PlaceRows {
    fn eq(&self, other: &Self) -> bool {
        if self.shares_storage(other) {
            return true;
        }
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}

impl Eq for PlaceRows {}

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
        Self(PlaceRowsRepr::Empty)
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
        match &places.0 {
            PlaceRowsRepr::Empty => None,
            PlaceRowsRepr::Open(table) => {
                self.children
                    .find(segment, |child| match &table.get(child)?.origin {
                        PlaceOrigin::Projection { segment, .. } => Some(segment),
                        PlaceOrigin::Root(_) => None,
                    })
            }
            PlaceRowsRepr::Narrow { slab, entry } => slab.child(*entry, self.children, segment),
            PlaceRowsRepr::Wide { slab, entry } => slab.child(*entry, self.children, segment),
            PlaceRowsRepr::WideNodes { slab, entry } => slab.child(*entry, self.children, segment),
            PlaceRowsRepr::WideChildren { slab, entry } => {
                slab.child(*entry, self.children, segment)
            }
        }
    }
}

enum CompactColumns {
    Narrow {
        nodes: Box<[[u16; 3]]>,
        labels: Vec<Segment>,
        children: Box<[[u16; 1]]>,
    },
    Wide {
        nodes: Box<[[u32; 3]]>,
        labels: Vec<Segment>,
        children: Box<[[u32; 1]]>,
    },
    WideNodes {
        nodes: Box<[[u32; 3]]>,
        labels: Vec<Segment>,
        children: Box<[[u16; 1]]>,
    },
    WideChildren {
        nodes: Box<[[u16; 3]]>,
        labels: Vec<Segment>,
        children: Box<[[u32; 1]]>,
    },
}

fn compact_open_columns(table: &IdTable<ExactPlaceId, PlaceRow>) -> Option<CompactColumns> {
    let mut nodes = Vec::with_capacity(table.len());
    let mut labels = Vec::new();
    let mut children = Vec::with_capacity(table.len());
    let mut label_lookup = arena::InlineProbeTable::<(Segment, u32)>::new();
    use std::hash::BuildHasher as _;
    for row in table.values() {
        let (parent, label) = match &row.origin {
            PlaceOrigin::Root(root) => (0, u32::try_from(root.get()).ok()?),
            PlaceOrigin::Projection { parent, segment } => {
                let hash = arena::BuildIndexHasher.hash_one(segment);
                let label = if let Some(&(_, existing)) =
                    label_lookup.get(hash, |&(candidate, _)| candidate == *segment)
                {
                    existing
                } else {
                    let next = u32::try_from(labels.len()).ok()?;
                    labels.push(*segment);
                    let _ = label_lookup.insert_unique(
                        hash,
                        |&(candidate, _)| candidate == *segment,
                        (*segment, next),
                    );
                    next
                };
                (u32::try_from(parent.get()).ok()?, label)
            }
        };
        nodes.push([parent, label, u32::try_from(children.len()).ok()?]);
        for child in row.children.as_slice() {
            children.push([u32::try_from(child.get()).ok()?]);
        }
    }
    Some(match (Indices::new(nodes), Indices::new(children)) {
        (Indices::Narrow(nodes), Indices::Narrow(children)) => CompactColumns::Narrow {
            nodes,
            labels,
            children,
        },
        (Indices::Wide(nodes), Indices::Wide(children)) => CompactColumns::Wide {
            nodes,
            labels,
            children,
        },
        (Indices::Wide(nodes), Indices::Narrow(children)) => CompactColumns::WideNodes {
            nodes,
            labels,
            children,
        },
        (Indices::Narrow(nodes), Indices::Wide(children)) => CompactColumns::WideChildren {
            nodes,
            labels,
            children,
        },
    })
}

impl PlaceRowsRepr {
    fn compact(table: &IdTable<ExactPlaceId, PlaceRow>) -> Option<Self> {
        match compact_open_columns(table)? {
            CompactColumns::Narrow {
                nodes,
                labels,
                children,
            } => Some(Self::Narrow {
                slab: CompactPlaceSlab::single(nodes, labels, children)?,
                entry: 0,
            }),
            CompactColumns::Wide {
                nodes,
                labels,
                children,
            } => Some(Self::Wide {
                slab: CompactPlaceSlab::single(nodes, labels, children)?,
                entry: 0,
            }),
            CompactColumns::WideNodes {
                nodes,
                labels,
                children,
            } => Some(Self::WideNodes {
                slab: CompactPlaceSlab::single(nodes, labels, children)?,
                entry: 0,
            }),
            CompactColumns::WideChildren {
                nodes,
                labels,
                children,
            } => Some(Self::WideChildren {
                slab: CompactPlaceSlab::single(nodes, labels, children)?,
                entry: 0,
            }),
        }
    }
}

struct SlabBuilder<Node, Child> {
    entries: Vec<PackedPlaceEntry>,
    nodes: Vec<[Node; 3]>,
    labels: Vec<Segment>,
    children: Vec<[Child; 1]>,
    pending: Vec<(usize, Option<(u64, u64)>, u32)>,
}

impl<Node, Child> Default for SlabBuilder<Node, Child> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            nodes: Vec::new(),
            labels: Vec::new(),
            children: Vec::new(),
            pending: Vec::new(),
        }
    }
}

impl<Node: Copy, Child: Copy> SlabBuilder<Node, Child> {
    fn push(
        &mut self,
        machine_index: usize,
        source_key: Option<(u64, u64)>,
        nodes: &[[Node; 3]],
        labels: &[Segment],
        children: &[[Child; 1]],
    ) {
        let entry_index =
            u32::try_from(self.entries.len()).expect("packed place entry count fits in u32");
        let node_start =
            u32::try_from(self.nodes.len()).expect("packed place node offset fits in u32");
        let node_len = u32::try_from(nodes.len()).expect("packed place node count fits in u32");
        let label_start =
            u32::try_from(self.labels.len()).expect("packed place label offset fits in u32");
        let label_len = u32::try_from(labels.len()).expect("packed place label count fits in u32");
        let child_start =
            u32::try_from(self.children.len()).expect("packed place child offset fits in u32");
        let child_len =
            u32::try_from(children.len()).expect("packed place child count fits in u32");
        self.nodes.extend_from_slice(nodes);
        self.labels.extend_from_slice(labels);
        self.children.extend_from_slice(children);
        self.entries.push(PackedPlaceEntry {
            node_start,
            node_len,
            label_start,
            label_len,
            child_start,
            child_len,
        });
        self.pending.push((machine_index, source_key, entry_index));
    }

    fn finish(
        self,
        machines: &mut [MachineTables],
        shared: &mut FlatFnvMap<(u64, u64), PlaceRows>,
        wrap: fn(Arc<CompactPlaceSlab<Node, Child>>, u32) -> PlaceRowsRepr,
    ) {
        if self.pending.is_empty() {
            return;
        }
        let slab = Arc::new(CompactPlaceSlab {
            entries: self.entries.into_boxed_slice(),
            nodes: self.nodes.into_boxed_slice(),
            labels: self.labels.into_boxed_slice(),
            children: self.children.into_boxed_slice(),
            wave_packed: true,
        });
        for (machine_index, source_key, entry) in self.pending {
            let packed = PlaceRows(wrap(Arc::clone(&slab), entry));
            if let Some(source_key) = source_key {
                shared.insert(source_key, packed.clone());
            }
            machines[machine_index].places = packed;
        }
    }
}

impl PlaceRows {
    pub(super) fn encode_cold(&self, writer: &mut super::cold_codec::ColdWriter) {
        fn write_compact_slab<Node: Copy + Into<u32>, Child: Copy + Into<u32>>(
            writer: &mut super::cold_codec::ColdWriter,
            nodes: &[[Node; 3]],
            labels: &[Segment],
            children: &[[Child; 1]],
        ) {
            writer.write_u8(0);
            writer.write_u32(u32::try_from(nodes.len()).expect("place nodes fit in u32"));
            writer.write_u32(u32::try_from(labels.len()).expect("place labels fit in u32"));
            writer.write_u32(u32::try_from(children.len()).expect("place children fit in u32"));
            for &segment in labels {
                writer.write_segment(segment);
            }
            for (slot, &[parent, label, first_child]) in nodes.iter().enumerate() {
                let next_child = nodes
                    .get(slot + 1)
                    .map_or(children.len() as u32, |&[_, _, next]| next.into());
                let child_count = next_child - first_child.into();
                writer.write_u32(parent.into());
                writer.write_u32(label.into());
                writer.write_u32(child_count);
            }
            for &[child] in children {
                writer.write_u32(child.into());
            }
        }

        match &self.0 {
            PlaceRowsRepr::Empty => {
                writer.write_u8(0);
                writer.write_u32(0);
                writer.write_u32(0);
                writer.write_u32(0);
            }
            PlaceRowsRepr::Narrow { slab, entry } => {
                write_compact_slab(
                    writer,
                    slab.nodes(*entry),
                    slab.labels(*entry),
                    slab.children(*entry),
                );
            }
            PlaceRowsRepr::Wide { slab, entry } => {
                write_compact_slab(
                    writer,
                    slab.nodes(*entry),
                    slab.labels(*entry),
                    slab.children(*entry),
                );
            }
            PlaceRowsRepr::WideNodes { slab, entry } => {
                write_compact_slab(
                    writer,
                    slab.nodes(*entry),
                    slab.labels(*entry),
                    slab.children(*entry),
                );
            }
            PlaceRowsRepr::WideChildren { slab, entry } => {
                write_compact_slab(
                    writer,
                    slab.nodes(*entry),
                    slab.labels(*entry),
                    slab.children(*entry),
                );
            }
            PlaceRowsRepr::Open(table) => {
                if let Some(columns) = compact_open_columns(table) {
                    match columns {
                        CompactColumns::Narrow {
                            nodes,
                            labels,
                            children,
                        } => write_compact_slab(writer, &nodes, &labels, &children),
                        CompactColumns::Wide {
                            nodes,
                            labels,
                            children,
                        } => write_compact_slab(writer, &nodes, &labels, &children),
                        CompactColumns::WideNodes {
                            nodes,
                            labels,
                            children,
                        } => write_compact_slab(writer, &nodes, &labels, &children),
                        CompactColumns::WideChildren {
                            nodes,
                            labels,
                            children,
                        } => write_compact_slab(writer, &nodes, &labels, &children),
                    }
                } else {
                    writer.write_u8(1);
                    writer
                        .write_u32(u32::try_from(table.len()).expect("open place rows fit in u32"));
                    for row in table.values() {
                        match row.origin {
                            PlaceOrigin::Root(root) => {
                                writer.write_u8(0);
                                writer.write_u64(root.get());
                            }
                            PlaceOrigin::Projection { parent, segment } => {
                                writer.write_u8(1);
                                writer.write_u64(parent.get());
                                writer.write_segment(segment);
                            }
                        }
                        let child_slice = row.children.as_slice();
                        writer.write_u32(
                            u32::try_from(child_slice.len()).expect("place children fit in u32"),
                        );
                        for &child in child_slice {
                            writer.write_u64(child.get());
                        }
                    }
                }
            }
        }
    }

    pub(super) fn decode_cold(
        reader: &mut super::cold_codec::ColdReader<'_>,
    ) -> Result<Self, super::cold_codec::ColdCodecError> {
        use super::cold_codec::ColdCodecError;
        match reader.read_u8()? {
            0 => {
                let node_count = reader.read_count()?;
                let label_count = reader.read_count()?;
                let child_count = reader.read_count()?;
                if node_count == 0 {
                    if label_count != 0 || child_count != 0 {
                        return Err(ColdCodecError::CorruptPlaceGraph);
                    }
                    return Ok(Self::default());
                }
                let mut labels = Vec::with_capacity(label_count.min(1024));
                for _ in 0..label_count {
                    labels.push(reader.read_segment()?);
                }
                let mut nodes = Vec::with_capacity(node_count.min(1024));
                let mut running_child_offset = 0u32;
                let node_count_u32 =
                    u32::try_from(node_count).map_err(|_| ColdCodecError::SizeLimitExceeded)?;
                let label_count_u32 =
                    u32::try_from(label_count).map_err(|_| ColdCodecError::SizeLimitExceeded)?;
                let child_count_u32 =
                    u32::try_from(child_count).map_err(|_| ColdCodecError::SizeLimitExceeded)?;
                for _ in 0..node_count {
                    let parent = reader.read_u32()?;
                    let label = reader.read_u32()?;
                    let node_children = reader.read_u32()?;
                    if parent == 0 {
                        if label == 0 {
                            return Err(ColdCodecError::InvalidIdentity);
                        }
                    } else if parent > node_count_u32 || label >= label_count_u32 {
                        return Err(ColdCodecError::CorruptPlaceGraph);
                    }
                    let next_offset = running_child_offset
                        .checked_add(node_children)
                        .ok_or(ColdCodecError::CorruptPlaceGraph)?;
                    if next_offset > child_count_u32 {
                        return Err(ColdCodecError::CorruptPlaceGraph);
                    }
                    nodes.push([parent, label, running_child_offset]);
                    running_child_offset = next_offset;
                }
                if running_child_offset != child_count_u32 {
                    return Err(ColdCodecError::CorruptPlaceGraph);
                }
                let mut children = Vec::with_capacity(child_count.min(1024));
                for _ in 0..child_count {
                    let child = reader.read_u32()?;
                    if child == 0 || child > node_count_u32 {
                        return Err(ColdCodecError::CorruptPlaceGraph);
                    }
                    children.push([child]);
                }
                let repr = match (Indices::new(nodes), Indices::new(children)) {
                    (Indices::Narrow(nodes), Indices::Narrow(children)) => PlaceRowsRepr::Narrow {
                        slab: CompactPlaceSlab::single(nodes, labels, children)
                            .ok_or(ColdCodecError::SizeLimitExceeded)?,
                        entry: 0,
                    },
                    (Indices::Wide(nodes), Indices::Wide(children)) => PlaceRowsRepr::Wide {
                        slab: CompactPlaceSlab::single(nodes, labels, children)
                            .ok_or(ColdCodecError::SizeLimitExceeded)?,
                        entry: 0,
                    },
                    (Indices::Wide(nodes), Indices::Narrow(children)) => PlaceRowsRepr::WideNodes {
                        slab: CompactPlaceSlab::single(nodes, labels, children)
                            .ok_or(ColdCodecError::SizeLimitExceeded)?,
                        entry: 0,
                    },
                    (Indices::Narrow(nodes), Indices::Wide(children)) => {
                        PlaceRowsRepr::WideChildren {
                            slab: CompactPlaceSlab::single(nodes, labels, children)
                                .ok_or(ColdCodecError::SizeLimitExceeded)?,
                            entry: 0,
                        }
                    }
                };
                Ok(Self(repr))
            }
            1 => {
                let row_count = reader.read_count()?;
                if row_count == 0 {
                    return Ok(Self::default());
                }
                let mut table = IdTable::default();
                for _ in 0..row_count {
                    let origin = match reader.read_u8()? {
                        0 => PlaceOrigin::Root(reader.read_id::<PlaceId>()?),
                        1 => {
                            let parent = reader.read_id::<ExactPlaceId>()?;
                            let segment = reader.read_segment()?;
                            PlaceOrigin::Projection { parent, segment }
                        }
                        _ => return Err(ColdCodecError::InvalidTag),
                    };
                    let child_count = reader.read_count()?;
                    let children = match child_count {
                        0 => Children::Empty,
                        1 => Children::One(reader.read_id::<ExactPlaceId>()?),
                        _ => {
                            let mut list = Vec::with_capacity(child_count.min(1024));
                            for _ in 0..child_count {
                                list.push(reader.read_id::<ExactPlaceId>()?);
                            }
                            Children::Many(Arc::new(list))
                        }
                    };
                    table.push(PlaceRow { origin, children });
                }
                Ok(Self(PlaceRowsRepr::Open(Arc::new(table))))
            }
            _ => Err(ColdCodecError::InvalidTag),
        }
    }

    #[inline]
    pub fn is_packed(&self) -> bool {
        match &self.0 {
            PlaceRowsRepr::Empty => true,
            PlaceRowsRepr::Open(table) => table.is_empty() && table.capacity() == 0,
            PlaceRowsRepr::Narrow { slab, .. } => slab.wave_packed,
            PlaceRowsRepr::Wide { slab, .. } => slab.wave_packed,
            PlaceRowsRepr::WideNodes { slab, .. } => slab.wave_packed,
            PlaceRowsRepr::WideChildren { slab, .. } => slab.wave_packed,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        match &self.0 {
            PlaceRowsRepr::Empty => 0,
            PlaceRowsRepr::Open(table) => table.len(),
            PlaceRowsRepr::Narrow { slab, entry } => slab.entry(*entry).node_len as usize,
            PlaceRowsRepr::Wide { slab, entry } => slab.entry(*entry).node_len as usize,
            PlaceRowsRepr::WideNodes { slab, entry } => slab.entry(*entry).node_len as usize,
            PlaceRowsRepr::WideChildren { slab, entry } => slab.entry(*entry).node_len as usize,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(crate) fn shares_storage(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (PlaceRowsRepr::Empty, PlaceRowsRepr::Empty) => true,
            (PlaceRowsRepr::Open(left), PlaceRowsRepr::Open(right)) => Arc::ptr_eq(left, right),
            (
                PlaceRowsRepr::Narrow {
                    slab: ls,
                    entry: le,
                },
                PlaceRowsRepr::Narrow {
                    slab: rs,
                    entry: re,
                },
            ) => Arc::ptr_eq(ls, rs) && le == re,
            (
                PlaceRowsRepr::Wide {
                    slab: ls,
                    entry: le,
                },
                PlaceRowsRepr::Wide {
                    slab: rs,
                    entry: re,
                },
            ) => Arc::ptr_eq(ls, rs) && le == re,
            (
                PlaceRowsRepr::WideNodes {
                    slab: ls,
                    entry: le,
                },
                PlaceRowsRepr::WideNodes {
                    slab: rs,
                    entry: re,
                },
            ) => Arc::ptr_eq(ls, rs) && le == re,
            (
                PlaceRowsRepr::WideChildren {
                    slab: ls,
                    entry: le,
                },
                PlaceRowsRepr::WideChildren {
                    slab: rs,
                    entry: re,
                },
            ) => Arc::ptr_eq(ls, rs) && le == re,
            (
                PlaceRowsRepr::Empty
                | PlaceRowsRepr::Open(_)
                | PlaceRowsRepr::Narrow { .. }
                | PlaceRowsRepr::Wide { .. }
                | PlaceRowsRepr::WideNodes { .. }
                | PlaceRowsRepr::WideChildren { .. },
                _,
            ) => false,
        }
    }

    fn identity_key(&self) -> ((u64, u64), bool) {
        match &self.0 {
            PlaceRowsRepr::Empty => ((0, 0), false),
            PlaceRowsRepr::Open(table) => (
                (Arc::as_ptr(table) as usize as u64, 0),
                Arc::strong_count(table) > 1,
            ),
            PlaceRowsRepr::Narrow { slab, entry } => (
                CompactPlaceSlab::identity_key(slab, *entry),
                Arc::strong_count(slab) > 1,
            ),
            PlaceRowsRepr::Wide { slab, entry } => (
                CompactPlaceSlab::identity_key(slab, *entry),
                Arc::strong_count(slab) > 1,
            ),
            PlaceRowsRepr::WideNodes { slab, entry } => (
                CompactPlaceSlab::identity_key(slab, *entry),
                Arc::strong_count(slab) > 1,
            ),
            PlaceRowsRepr::WideChildren { slab, entry } => (
                CompactPlaceSlab::identity_key(slab, *entry),
                Arc::strong_count(slab) > 1,
            ),
        }
    }

    pub fn keys(&self) -> impl ExactSizeIterator<Item = ExactPlaceId> {
        (0..self.len()).map(|slot| ExactPlaceId::new(slot as u64 + 1).expect("dense place ID"))
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (ExactPlaceId, PlaceView<'_>)> {
        self.keys()
            .map(|id| (id, self.get(id).expect("dense place row")))
    }

    // Single `match` + single `Arc` dereference so callers that only inspect
    // origin or children elide the rest of the view, including through checked().
    #[inline(always)]
    pub fn get(&self, id: ExactPlaceId) -> Option<PlaceView<'_>> {
        let slot = usize::try_from(id.get() - 1).ok()?;
        match &self.0 {
            PlaceRowsRepr::Empty => None,
            PlaceRowsRepr::Open(table) => table.get(id).map(|row| PlaceView {
                origin: row.origin,
                children: ChildIds::Open(row.children.as_slice()),
            }),
            PlaceRowsRepr::Narrow { slab, entry } => slab.get(*entry, slot, ChildIds::Narrow),
            PlaceRowsRepr::Wide { slab, entry } => slab.get(*entry, slot, ChildIds::Wide),
            PlaceRowsRepr::WideNodes { slab, entry } => slab.get(*entry, slot, ChildIds::Narrow),
            PlaceRowsRepr::WideChildren { slab, entry } => slab.get(*entry, slot, ChildIds::Wide),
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
        match &self.0 {
            PlaceRowsRepr::Open(table) => Some(table),
            PlaceRowsRepr::Empty
            | PlaceRowsRepr::Narrow { .. }
            | PlaceRowsRepr::Wide { .. }
            | PlaceRowsRepr::WideNodes { .. }
            | PlaceRowsRepr::WideChildren { .. } => None,
        }
    }

    pub(super) fn edit(&mut self) -> &mut IdTable<ExactPlaceId, PlaceRow> {
        if matches!(self.0, PlaceRowsRepr::Empty) {
            self.0 = PlaceRowsRepr::Open(Arc::new(IdTable::default()));
        } else if self.open().is_none() {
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
            self.0 = PlaceRowsRepr::Open(Arc::new(table));
        }
        let PlaceRowsRepr::Open(table) = &mut self.0 else {
            unreachable!("opened above")
        };
        Arc::make_mut(table)
    }

    pub fn push(&mut self, row: PlaceRow) -> ExactPlaceId {
        self.edit().push(row)
    }

    pub fn truncate(&mut self, orig_len: usize) {
        if self.len() <= orig_len {
            return;
        }
        let table = self.edit();
        while table.len() > orig_len {
            let _ = table.pop();
        }
        let limit = orig_len as u64;
        for (_, row) in table.iter_mut() {
            match &mut row.children {
                Children::Empty => {}
                Children::One(child) => {
                    if child.get() > limit {
                        row.children = Children::Empty;
                    }
                }
                Children::Many(children) => {
                    let list = Arc::make_mut(children);
                    list.retain(|child| child.get() <= limit);
                    if list.is_empty() {
                        row.children = Children::Empty;
                    } else if list.len() == 1 {
                        let single = list[0];
                        row.children = Children::One(single);
                    }
                }
            }
        }
    }

    pub fn compact(&mut self) {
        let PlaceRowsRepr::Open(table_arc) = &mut self.0 else {
            return;
        };
        if table_arc.is_empty() {
            self.0 = PlaceRowsRepr::Empty;
            return;
        }
        let Some(table) = Arc::get_mut(table_arc) else {
            return;
        };
        if table.len() >= 16
            && let Some(compact) = PlaceRowsRepr::compact(table)
        {
            self.0 = compact;
            return;
        }
        if table.capacity() >= 16 && table.capacity() > table.len() + table.len() / 8 {
            table.shrink_to_fit();
        }
        for (_, row) in table.iter_mut() {
            row.children.compact();
        }
    }

    /// Consolidates one wave of machines' `PlaceRows` into up to 4 width-matched
    /// contiguous `CompactPlaceSlab` allocations on the current thread, preserving
    /// sharing across machines and immediately dropping prior worker-thread buffers.
    /// Already wave-packed machines are skipped in O(1).
    pub(super) fn pack_wave(
        machines: &mut [MachineTables],
        shared: &mut FlatFnvMap<(u64, u64), PlaceRows>,
    ) {
        if machines.iter().all(|machine| machine.places.is_packed()) {
            return;
        }
        let mut narrow = SlabBuilder::<u16, u16>::default();
        let mut wide = SlabBuilder::<u32, u32>::default();
        let mut wide_nodes = SlabBuilder::<u32, u16>::default();
        let mut wide_children = SlabBuilder::<u16, u32>::default();
        let mut wave_seen: FlatFnvMap<(u64, u64), usize> = FlatFnvMap::default();
        let mut wave_duplicates: Vec<(usize, usize)> = Vec::new();

        for (machine_index, machine) in machines.iter_mut().enumerate() {
            if machine.places.is_empty() {
                machine.places = Self::default();
                continue;
            }
            if machine.places.is_packed() {
                continue;
            }
            let (source_key, is_shared) = machine.places.identity_key();
            if let Some(existing) = shared.get(source_key) {
                machine.places = existing.clone();
                continue;
            }
            if let Some(&leader_machine_index) = wave_seen.get(source_key) {
                wave_duplicates.push((machine_index, leader_machine_index));
                continue;
            }
            let shared_record = is_shared.then_some(source_key);
            if is_shared {
                wave_seen.insert(source_key, machine_index);
            }
            match &machine.places.0 {
                PlaceRowsRepr::Empty => {}
                PlaceRowsRepr::Open(table) => {
                    if let Some(columns) = compact_open_columns(table) {
                        match columns {
                            CompactColumns::Narrow {
                                nodes,
                                labels,
                                children,
                            } => narrow.push(
                                machine_index,
                                shared_record,
                                &nodes,
                                &labels,
                                &children,
                            ),
                            CompactColumns::Wide {
                                nodes,
                                labels,
                                children,
                            } => {
                                wide.push(machine_index, shared_record, &nodes, &labels, &children)
                            }
                            CompactColumns::WideNodes {
                                nodes,
                                labels,
                                children,
                            } => wide_nodes.push(
                                machine_index,
                                shared_record,
                                &nodes,
                                &labels,
                                &children,
                            ),
                            CompactColumns::WideChildren {
                                nodes,
                                labels,
                                children,
                            } => wide_children.push(
                                machine_index,
                                shared_record,
                                &nodes,
                                &labels,
                                &children,
                            ),
                        }
                    } else {
                        let rehomed = PlaceRows(PlaceRowsRepr::Open(Arc::new(
                            IdTable::from_rows(table.iter().map(|(id, row)| (id, row.clone())))
                                .expect("dense open place rows"),
                        )));
                        if is_shared {
                            shared.insert(source_key, rehomed.clone());
                        }
                        machine.places = rehomed;
                    }
                }
                PlaceRowsRepr::Narrow { slab, entry } => {
                    narrow.push(
                        machine_index,
                        shared_record,
                        slab.nodes(*entry),
                        slab.labels(*entry),
                        slab.children(*entry),
                    );
                }
                PlaceRowsRepr::Wide { slab, entry } => {
                    wide.push(
                        machine_index,
                        shared_record,
                        slab.nodes(*entry),
                        slab.labels(*entry),
                        slab.children(*entry),
                    );
                }
                PlaceRowsRepr::WideNodes { slab, entry } => {
                    wide_nodes.push(
                        machine_index,
                        shared_record,
                        slab.nodes(*entry),
                        slab.labels(*entry),
                        slab.children(*entry),
                    );
                }
                PlaceRowsRepr::WideChildren { slab, entry } => {
                    wide_children.push(
                        machine_index,
                        shared_record,
                        slab.nodes(*entry),
                        slab.labels(*entry),
                        slab.children(*entry),
                    );
                }
            }
        }

        narrow.finish(machines, shared, |slab, entry| PlaceRowsRepr::Narrow {
            slab,
            entry,
        });
        wide.finish(machines, shared, |slab, entry| PlaceRowsRepr::Wide {
            slab,
            entry,
        });
        wide_nodes.finish(machines, shared, |slab, entry| PlaceRowsRepr::WideNodes {
            slab,
            entry,
        });
        wide_children.finish(machines, shared, |slab, entry| {
            PlaceRowsRepr::WideChildren { slab, entry }
        });

        for (machine_index, leader_machine_index) in wave_duplicates {
            machines[machine_index].places = machines[leader_machine_index].places.clone();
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
                let open = PlaceRows(PlaceRowsRepr::Open(Arc::new(
                    places.open().expect("open before compact").clone(),
                )));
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

    #[test]
    fn wave_packed_place_slab_preserves_all_widths_sharing_and_copy_on_write() {
        let machine = MachineId::new(1).unwrap();
        let build_table = |root_count: u64, first_root: u64, compact: bool| {
            let mut places = PlaceRows::default();
            for offset in 0..root_count {
                places.push(PlaceRow {
                    origin: PlaceOrigin::Root(PlaceId::new(first_root + offset).unwrap()),
                    children: Children::Empty,
                });
            }
            let root = ExactPlaceId::new(1).unwrap();
            for index in [6u64, 2, 4] {
                intern_projection(machine, &mut places, root, Segment::FixedIndex(index)).unwrap();
            }
            if compact {
                places.compact();
            }
            places
        };

        let small_open = build_table(4, 1, false);
        let narrow = build_table(32, 1, true);
        let wide_nodes = build_table(32, u64::from(u16::MAX) + 10, true);
        let wide_children = build_table(u64::from(u16::MAX) - 1, 1, true);
        let wide = build_table(u64::from(u16::MAX) - 1, u64::from(u16::MAX) + 10, true);
        let shared_clone = narrow.clone();
        let empty = PlaceRows::default();

        let originals = [
            small_open.clone(),
            narrow.clone(),
            shared_clone.clone(),
            wide_nodes.clone(),
            wide_children.clone(),
            wide.clone(),
            empty.clone(),
        ];

        let mut machines: Vec<MachineTables> = originals
            .iter()
            .cloned()
            .map(|places| MachineTables {
                places,
                ..MachineTables::default()
            })
            .collect();
        let mut shared = FlatFnvMap::default();
        PlaceRows::pack_wave(&mut machines, &mut shared);

        // Shared tables stay shared after packing; empty tables stay zero-alloc Empty.
        assert!(machines[1].places.shares_storage(&machines[2].places));
        assert!(matches!(machines[6].places.0, PlaceRowsRepr::Empty));
        assert!(machines.iter().all(|entry| entry.places.is_packed()));

        // A second wave-pack pass is an O(1) no-op and preserves exact slab identity.
        let snapshot_before_repack = machines[1].places.clone();
        let mut shared_second = FlatFnvMap::default();
        PlaceRows::pack_wave(&mut machines, &mut shared_second);
        assert!(machines[1].places.shares_storage(&snapshot_before_repack));

        for (original, packed_machine) in originals.iter().zip(machines.iter()) {
            let packed = &packed_machine.places;
            assert!(original.iter().eq(packed.iter()));
            assert_eq!(
                arena::BuildIndexHasher.hash_one(original),
                arena::BuildIndexHasher.hash_one(packed)
            );
            if !original.is_empty() {
                assert!(packed.open().is_none());
                let root = ExactPlaceId::new(1).unwrap();
                let view = packed.get(root).unwrap();
                for index in [1u64, 2, 3, 4, 6, 7] {
                    let segment = Segment::FixedIndex(index);
                    assert_eq!(
                        original.get(root).unwrap().child(original, segment),
                        view.child(packed, segment)
                    );
                }
            }
        }

        // Editing one wave-packed machine detaches only that machine.
        let original_len = machines[1].places.len();
        let added = intern_projection(
            machine,
            &mut machines[1].places,
            ExactPlaceId::new(1).unwrap(),
            Segment::FixedIndex(9),
        )
        .unwrap();
        assert_eq!(machines[1].places.len(), original_len + 1);
        assert!(machines[1].places.get(added).is_some());
        assert_eq!(machines[2].places.len(), original_len);
        assert!(machines[2].places.get(added).is_none());
    }
}
