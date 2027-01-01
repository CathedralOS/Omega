// Support module for `propositions`: provides the machine-local hash-consed
// `Rows<T>`, deduplicated `Slices<T>`, parallel `SharedColumn<T>`, and the
// stack-safe `postorder` traversal backing `MachinePropositions`. Every
// hash match is verified with full equality so collisions never alias rows.
// Phase blocks are lazily boxed (`Option<Box<...>>`) so empty or shared arenas
// pay only 24 bytes inline, and wave packing consolidates frozen body blocks
// across a wave into shared slab allocations.
use arena::FlatFnvMap;
use std::hash::{BuildHasher, Hash};
use std::sync::Arc;

const EMPTY_SLOT: u32 = u32::MAX; // Sentinel for an empty bucket or end of a collision chain; limits arena to `u32::MAX` rows.
const INITIAL_BUCKETS: usize = 16;
const HASH_TABLE_THRESHOLD: usize = 8; // Below 8 rows we scan `hashes` linearly instead of allocating `buckets`/`previous`.
pub(super) const INLINE_RECURSION_DEPTH: u8 = 32; // Max call-stack depth before falling back to heap-backed `postorder`.

#[derive(Debug, Clone, Default)]
struct Index {
    buckets: Vec<u32>, // Empty below `HASH_TABLE_THRESHOLD`; power-of-two head indices into `hashes` once promoted.
    previous: Vec<u32>, // Intrusive singly-linked collision chain per slot (`EMPTY_SLOT` terminates).
    hashes: Vec<u64>, // Cached 64-bit hashes parallel to the arena's values; avoids re-hashing on rehash.
}

impl Index {
    fn find(&self, hash: u64, equal: impl Fn(u32) -> bool) -> Option<u32> {
        find_in_index(&self.buckets, &self.previous, &self.hashes, hash, equal)
    }

    fn promote_to_buckets(&mut self) {
        let mask = INITIAL_BUCKETS - 1;
        self.buckets.clear();
        self.buckets.resize(INITIAL_BUCKETS, EMPTY_SLOT);
        self.previous.clear();
        self.previous.reserve(self.hashes.len());
        for (slot, &hash) in self.hashes.iter().enumerate() {
            let bucket = (hash as usize) & mask;
            self.previous.push(self.buckets[bucket]);
            self.buckets[bucket] = slot as u32;
        }
    }

    fn ensure_capacity_for_insert(&mut self) {
        let next_len = self.hashes.len() + 1;
        // Keep load factor <= 75% using integer multiplication to avoid division.
        if next_len * 4 <= self.buckets.len() * 3 {
            return;
        }
        let target_buckets = self
            .buckets
            .len()
            .checked_mul(2)
            .expect("machine proof arena bucket table overflow");
        let mask = target_buckets - 1;
        self.buckets.clear();
        self.buckets.resize(target_buckets, EMPTY_SLOT);
        for (slot, &hash) in self.hashes.iter().enumerate() {
            let bucket = (hash as usize) & mask;
            self.previous[slot] = self.buckets[bucket];
            self.buckets[bucket] = slot as u32;
        }
    }

    fn append(&mut self, hash: u64) -> u32 {
        let id = u32::try_from(self.hashes.len())
            .ok()
            .filter(|&id| id < EMPTY_SLOT)
            .expect("machine proof arena exceeds 32-bit addressing");
        if self.buckets.is_empty() {
            self.hashes.push(hash);
            if self.hashes.len() >= HASH_TABLE_THRESHOLD {
                self.promote_to_buckets();
            }
            return id;
        }
        self.ensure_capacity_for_insert();
        let bucket = (hash as usize) & (self.buckets.len() - 1);
        self.previous.push(self.buckets[bucket]);
        self.hashes.push(hash);
        self.buckets[bucket] = id;
        id
    }

    fn shrink_to_fit(&mut self) {
        self.buckets.shrink_to_fit();
        self.previous.shrink_to_fit();
        self.hashes.shrink_to_fit();
    }
}

#[inline]
fn find_in_index(
    buckets: &[u32],
    previous: &[u32],
    hashes: &[u64],
    hash: u64,
    equal: impl Fn(u32) -> bool,
) -> Option<u32> {
    if buckets.is_empty() {
        for (slot, &stored) in hashes.iter().enumerate() {
            if stored == hash && equal(slot as u32) {
                return Some(slot as u32);
            }
        }
        return None;
    }
    let mask = buckets.len() - 1;
    let mut id = buckets[(hash as usize) & mask];
    while id != EMPTY_SLOT {
        let slot = id as usize;
        if hashes[slot] == hash && equal(id) {
            return Some(id);
        }
        id = previous[slot];
    }
    None
}

// Body facts occupy the same prefix in every judgment. The phase adds
// contract and join nodes after that prefix, keeping existing IDs stable.
#[derive(Debug, Clone)]
struct RowBlock<T> {
    values: Vec<T>,
    index: Index,
}

impl<T> Default for RowBlock<T> {
    fn default() -> Self {
        Self {
            values: Vec::new(),
            index: Index::default(),
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct PackedRowMeta {
    values_start: u32,
    values_len: u32,
    buckets_start: u32,
    buckets_len: u32,
    previous_start: u32,
}

#[derive(Debug)]
struct PackedRowSlab<T> {
    entries: Box<[PackedRowMeta]>,
    values: Box<[T]>,
    hashes: Box<[u64]>,
    buckets: Box<[u32]>,
    previous: Box<[u32]>,
}

impl<T> PackedRowSlab<T> {
    #[inline]
    fn values(&self, entry: u32) -> &[T] {
        let meta = self.entries[entry as usize];
        let start = meta.values_start as usize;
        &self.values[start..start + meta.values_len as usize]
    }

    #[inline]
    fn find(&self, entry: u32, hash: u64, equal: impl Fn(u32) -> bool) -> Option<u32> {
        let meta = self.entries[entry as usize];
        let v_start = meta.values_start as usize;
        let v_len = meta.values_len as usize;
        let hashes = &self.hashes[v_start..v_start + v_len];
        let buckets = if meta.buckets_len == 0 {
            &[]
        } else {
            let b_start = meta.buckets_start as usize;
            &self.buckets[b_start..b_start + meta.buckets_len as usize]
        };
        let previous = if meta.buckets_len == 0 {
            &[]
        } else {
            let p_start = meta.previous_start as usize;
            &self.previous[p_start..p_start + v_len]
        };
        find_in_index(buckets, previous, hashes, hash, equal)
    }
}

#[derive(Debug, Clone)]
enum RowBody<T> {
    Empty,
    Owned(Arc<RowBlock<T>>),
    Packed {
        slab: Arc<PackedRowSlab<T>>,
        entry: u32,
    },
}

#[derive(Debug, Clone)]
pub(super) struct Rows<T> {
    body: RowBody<T>,
    phase: Option<Box<RowBlock<T>>>,
}

const _: () = assert!(std::mem::size_of::<Rows<u32>>() == 24);

impl<T: Hash> Hash for Rows<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let body = self.body_values();
        let phase = self
            .phase
            .as_deref()
            .map_or(&[][..], |b| b.values.as_slice());
        (body.len() + phase.len()).hash(state);
        for item in body {
            item.hash(state);
        }
        for item in phase {
            item.hash(state);
        }
    }
}

impl<T> Default for Rows<T> {
    fn default() -> Self {
        Self {
            body: RowBody::Empty,
            phase: None,
        }
    }
}

impl<T> Rows<T> {
    #[inline]
    fn body_values(&self) -> &[T] {
        match &self.body {
            RowBody::Empty => &[],
            RowBody::Owned(block) => block.values.as_slice(),
            RowBody::Packed { slab, entry } => slab.values(*entry),
        }
    }

    pub fn is_body_packed(&self) -> bool {
        match &self.body {
            RowBody::Empty | RowBody::Packed { .. } => true,
            RowBody::Owned(block) => block.values.is_empty(),
        }
    }

    pub fn len(&self) -> usize {
        self.body_values().len() + self.phase.as_deref().map_or(0, |phase| phase.values.len())
    }

    pub fn get(&self, id: u32) -> &T {
        let id = id as usize;
        let body = self.body_values();
        if id < body.len() {
            &body[id]
        } else {
            &self.phase.as_deref().expect("phase row exists").values[id - body.len()]
        }
    }
}

impl<T: Eq + Hash> Rows<T> {
    pub fn share_body(&mut self) {
        let Some(phase) = self.phase.take() else {
            return;
        };
        if phase.values.is_empty() {
            return;
        }
        assert!(
            matches!(self.body, RowBody::Empty),
            "body rows already shared"
        );
        let mut block = *phase;
        block.values.shrink_to_fit();
        block.index.shrink_to_fit();
        self.body = RowBody::Owned(Arc::new(block));
    }

    #[inline]
    fn find_in_body(&self, hash: u64, value: &T) -> Option<u32> {
        match &self.body {
            RowBody::Empty => None,
            RowBody::Owned(body) => body
                .index
                .find(hash, |id| &body.values[id as usize] == value),
            RowBody::Packed { slab, entry } => {
                let values = slab.values(*entry);
                slab.find(*entry, hash, |id| &values[id as usize] == value)
            }
        }
    }

    pub fn find(&self, value: &T) -> Option<u32> {
        let hash = arena::BuildIndexHasher.hash_one(value);
        if let Some(id) = self.find_in_body(hash, value) {
            return Some(id);
        }
        let phase = self.phase.as_deref()?;
        let offset = self.body_values().len();
        phase
            .index
            .find(hash, |id| &phase.values[id as usize] == value)
            .map(|local| u32::try_from(offset + local as usize).expect("valid row"))
    }

    pub fn intern(&mut self, value: T) -> u32 {
        let hash = arena::BuildIndexHasher.hash_one(&value);
        if let Some(id) = self.find_in_body(hash, &value) {
            return id;
        }
        let offset = self.body_values().len();
        let phase = self
            .phase
            .get_or_insert_with(|| Box::new(RowBlock::default()));
        let local = if phase.values.is_empty() {
            phase.values.push(value);
            phase.index.append(hash)
        } else {
            phase
                .index
                .find(hash, |id| phase.values[id as usize] == value)
                .unwrap_or_else(|| {
                    phase.values.push(value);
                    phase.index.append(hash)
                })
        };
        u32::try_from(offset + local as usize)
            .expect("machine proof arena exceeds 32-bit addressing")
    }

    pub fn intern_ref(&mut self, value: &T) -> u32
    where
        T: Clone,
    {
        let hash = arena::BuildIndexHasher.hash_one(value);
        if let Some(id) = self.find_in_body(hash, value) {
            return id;
        }
        let offset = self.body_values().len();
        let phase = self
            .phase
            .get_or_insert_with(|| Box::new(RowBlock::default()));
        let local = if phase.values.is_empty() {
            phase.values.push(value.clone());
            phase.index.append(hash)
        } else {
            phase
                .index
                .find(hash, |id| &phase.values[id as usize] == value)
                .unwrap_or_else(|| {
                    phase.values.push(value.clone());
                    phase.index.append(hash)
                })
        };
        u32::try_from(offset + local as usize)
            .expect("machine proof arena exceeds 32-bit addressing")
    }

    pub fn pack_wave<'a>(rows_iter: impl Iterator<Item = &'a mut Self>)
    where
        T: Clone + 'a,
    {
        let mut items: Vec<&'a mut Self> = rows_iter.collect();
        if items.iter().all(|item| item.is_body_packed()) {
            return;
        }
        let mut entries: Vec<PackedRowMeta> = Vec::new();
        let mut values: Vec<T> = Vec::new();
        let mut hashes: Vec<u64> = Vec::new();
        let mut buckets: Vec<u32> = Vec::new();
        let mut previous: Vec<u32> = Vec::new();
        let mut shared_arcs: FlatFnvMap<usize, u32> = FlatFnvMap::default();
        let mut pending: Vec<(usize, u32)> = Vec::new();

        for (slot, item) in items.iter_mut().enumerate() {
            let RowBody::Owned(arc) = &item.body else {
                continue;
            };
            if arc.values.is_empty() {
                item.body = RowBody::Empty;
                continue;
            }
            let ptr = Arc::as_ptr(arc) as usize;
            if let Some(&existing_entry) = shared_arcs.get(ptr) {
                item.body = RowBody::Empty;
                pending.push((slot, existing_entry));
                continue;
            }
            let is_shared = Arc::strong_count(arc) > 1;
            let entry_index =
                u32::try_from(entries.len()).expect("row wave slab entry count fits in u32");
            let values_start =
                u32::try_from(values.len()).expect("row wave slab values offset fits in u32");
            let values_len =
                u32::try_from(arc.values.len()).expect("row wave slab values len fits in u32");
            let buckets_start =
                u32::try_from(buckets.len()).expect("row wave slab buckets offset fits in u32");
            let buckets_len = u32::try_from(arc.index.buckets.len())
                .expect("row wave slab buckets len fits in u32");
            let previous_start =
                u32::try_from(previous.len()).expect("row wave slab previous offset fits in u32");

            let taken = std::mem::replace(&mut item.body, RowBody::Empty);
            if let RowBody::Owned(arc) = taken {
                match Arc::try_unwrap(arc) {
                    Ok(block) => {
                        values.extend(block.values);
                        hashes.extend(block.index.hashes);
                        if buckets_len > 0 {
                            buckets.extend(block.index.buckets);
                            previous.extend(block.index.previous);
                        }
                    }
                    Err(still_shared) => {
                        values.extend(still_shared.values.iter().cloned());
                        hashes.extend_from_slice(&still_shared.index.hashes);
                        if buckets_len > 0 {
                            buckets.extend_from_slice(&still_shared.index.buckets);
                            previous.extend_from_slice(&still_shared.index.previous);
                        }
                    }
                }
            }
            entries.push(PackedRowMeta {
                values_start,
                values_len,
                buckets_start,
                buckets_len,
                previous_start,
            });
            if is_shared {
                shared_arcs.insert(ptr, entry_index);
            }
            pending.push((slot, entry_index));
        }

        if pending.is_empty() {
            return;
        }
        let slab = Arc::new(PackedRowSlab {
            entries: entries.into_boxed_slice(),
            values: values.into_boxed_slice(),
            hashes: hashes.into_boxed_slice(),
            buckets: buckets.into_boxed_slice(),
            previous: previous.into_boxed_slice(),
        });
        for (slot, entry) in pending {
            items[slot].body = RowBody::Packed {
                slab: Arc::clone(&slab),
                entry,
            };
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Span {
    start: u32,
    len: u32,
}

impl Span {
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    pub const fn is_empty(self) -> bool {
        self.len == 0
    }
}

#[derive(Debug)]
struct PackedColumnSlab<T> {
    entries: Box<[(u32, u32)]>,
    values: Box<[T]>,
}

#[derive(Debug, Clone)]
enum SharedColumnBody<T> {
    Empty,
    Owned(Arc<Vec<T>>),
    Packed {
        slab: Arc<PackedColumnSlab<T>>,
        entry: u32,
    },
}

#[derive(Debug, Clone)]
struct ColumnBlock<T> {
    values: Vec<T>,
}

impl<T> Default for ColumnBlock<T> {
    fn default() -> Self {
        Self { values: Vec::new() }
    }
}

/// Dense metadata column indexed by `Rows` IDs, sharing its frozen body prefix
/// across clones just like `Rows` and `Slices`.
#[derive(Debug, Clone)]
pub(super) struct SharedColumn<T> {
    body: SharedColumnBody<T>,
    phase: Option<Box<ColumnBlock<T>>>,
}

const _: () = assert!(std::mem::size_of::<SharedColumn<u64>>() == 24);

impl<T: Hash> Hash for SharedColumn<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let body = self.body_slice();
        let phase = self
            .phase
            .as_deref()
            .map_or(&[][..], |phase| phase.values.as_slice());
        (body.len() + phase.len()).hash(state);
        for item in body {
            item.hash(state);
        }
        for item in phase {
            item.hash(state);
        }
    }
}

impl<T> Default for SharedColumn<T> {
    fn default() -> Self {
        Self {
            body: SharedColumnBody::Empty,
            phase: None,
        }
    }
}

impl<T> SharedColumn<T> {
    #[inline]
    fn body_slice(&self) -> &[T] {
        match &self.body {
            SharedColumnBody::Empty => &[],
            SharedColumnBody::Owned(rows) => rows.as_slice(),
            SharedColumnBody::Packed { slab, entry } => {
                let (start, len) = slab.entries[*entry as usize];
                let start = start as usize;
                &slab.values[start..start + len as usize]
            }
        }
    }

    pub fn is_body_packed(&self) -> bool {
        match &self.body {
            SharedColumnBody::Empty | SharedColumnBody::Packed { .. } => true,
            SharedColumnBody::Owned(rows) => rows.is_empty(),
        }
    }
}

impl<T: Copy> SharedColumn<T> {
    pub fn share_body(&mut self) {
        let Some(phase) = self.phase.take() else {
            return;
        };
        if phase.values.is_empty() {
            return;
        }
        assert!(
            matches!(self.body, SharedColumnBody::Empty),
            "body column already shared"
        );
        let mut block = phase.values;
        block.shrink_to_fit();
        self.body = SharedColumnBody::Owned(Arc::new(block));
    }

    pub fn len(&self) -> usize {
        self.body_slice().len() + self.phase.as_deref().map_or(0, |phase| phase.values.len())
    }

    pub fn push(&mut self, value: T) {
        self.phase
            .get_or_insert_with(|| Box::new(ColumnBlock::default()))
            .values
            .push(value);
    }

    pub fn get(&self, id: u32) -> Option<T> {
        let id = id as usize;
        let body = self.body_slice();
        if id < body.len() {
            Some(body[id])
        } else {
            self.phase.as_deref()?.values.get(id - body.len()).copied()
        }
    }

    pub fn pack_wave<'a>(columns_iter: impl Iterator<Item = &'a mut Self>)
    where
        T: 'a,
    {
        let mut items: Vec<&'a mut Self> = columns_iter.collect();
        if items.iter().all(|item| item.is_body_packed()) {
            return;
        }
        let mut entries: Vec<(u32, u32)> = Vec::new();
        let mut values: Vec<T> = Vec::new();
        let mut shared_arcs: FlatFnvMap<usize, u32> = FlatFnvMap::default();
        let mut pending: Vec<(usize, u32)> = Vec::new();

        for (slot, item) in items.iter_mut().enumerate() {
            let SharedColumnBody::Owned(arc) = &item.body else {
                continue;
            };
            if arc.is_empty() {
                item.body = SharedColumnBody::Empty;
                continue;
            }
            let ptr = Arc::as_ptr(arc) as usize;
            if let Some(&existing_entry) = shared_arcs.get(ptr) {
                item.body = SharedColumnBody::Empty;
                pending.push((slot, existing_entry));
                continue;
            }
            let is_shared = Arc::strong_count(arc) > 1;
            let entry_index =
                u32::try_from(entries.len()).expect("column wave slab entry count fits in u32");
            let start = u32::try_from(values.len()).expect("column wave slab offset fits in u32");
            let len = u32::try_from(arc.len()).expect("column wave slab len fits in u32");
            values.extend_from_slice(arc.as_slice());
            item.body = SharedColumnBody::Empty;
            entries.push((start, len));
            if is_shared {
                shared_arcs.insert(ptr, entry_index);
            }
            pending.push((slot, entry_index));
        }

        if pending.is_empty() {
            return;
        }
        let slab = Arc::new(PackedColumnSlab {
            entries: entries.into_boxed_slice(),
            values: values.into_boxed_slice(),
        });
        for (slot, entry) in pending {
            items[slot].body = SharedColumnBody::Packed {
                slab: Arc::clone(&slab),
                entry,
            };
        }
    }
}

#[derive(Debug, Clone)]
struct OperandBlock<T> {
    elements: Vec<T>,
    spans: Vec<Span>,
    index: Index,
}

impl<T> Default for OperandBlock<T> {
    fn default() -> Self {
        Self {
            elements: Vec::new(),
            spans: Vec::new(),
            index: Index::default(),
        }
    }
}

impl<T> OperandBlock<T> {
    fn get(&self, span: Span, offset: usize) -> &[T] {
        let start = span.start as usize - offset;
        &self.elements[start..start + span.len as usize]
    }
}

#[derive(Debug, Clone, Copy)]
struct PackedSliceMeta {
    elements_start: u32,
    elements_len: u32,
    spans_start: u32,
    spans_len: u32,
    buckets_start: u32,
    buckets_len: u32,
    previous_start: u32,
}

#[derive(Debug)]
struct PackedSliceSlab<T> {
    entries: Box<[PackedSliceMeta]>,
    elements: Box<[T]>,
    spans: Box<[Span]>,
    hashes: Box<[u64]>,
    buckets: Box<[u32]>,
    previous: Box<[u32]>,
}

impl<T> PackedSliceSlab<T> {
    #[inline]
    fn elements(&self, entry: u32) -> &[T] {
        let meta = self.entries[entry as usize];
        let start = meta.elements_start as usize;
        &self.elements[start..start + meta.elements_len as usize]
    }

    #[inline]
    fn spans(&self, entry: u32) -> &[Span] {
        let meta = self.entries[entry as usize];
        let start = meta.spans_start as usize;
        &self.spans[start..start + meta.spans_len as usize]
    }

    #[inline]
    fn get(&self, entry: u32, span: Span) -> &[T] {
        let meta = self.entries[entry as usize];
        let start = meta.elements_start as usize + span.start as usize;
        &self.elements[start..start + span.len as usize]
    }

    #[inline]
    fn find(&self, entry: u32, hash: u64, equal: impl Fn(u32) -> bool) -> Option<u32> {
        let meta = self.entries[entry as usize];
        let s_start = meta.spans_start as usize;
        let s_len = meta.spans_len as usize;
        let hashes = &self.hashes[s_start..s_start + s_len];
        let buckets = if meta.buckets_len == 0 {
            &[]
        } else {
            let b_start = meta.buckets_start as usize;
            &self.buckets[b_start..b_start + meta.buckets_len as usize]
        };
        let previous = if meta.buckets_len == 0 {
            &[]
        } else {
            let p_start = meta.previous_start as usize;
            &self.previous[p_start..p_start + s_len]
        };
        find_in_index(buckets, previous, hashes, hash, equal)
    }
}

#[derive(Debug, Clone)]
enum SliceBody<T> {
    Empty,
    Owned(Arc<OperandBlock<T>>),
    Packed {
        slab: Arc<PackedSliceSlab<T>>,
        entry: u32,
    },
}

#[derive(Debug, Clone)]
pub(super) struct Slices<T> {
    body: SliceBody<T>,
    phase: Option<Box<OperandBlock<T>>>,
}

const _: () = assert!(std::mem::size_of::<Slices<u32>>() == 24);

impl<T: Hash> Hash for Slices<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let body = self.body_elements();
        let phase = self
            .phase
            .as_deref()
            .map_or(&[][..], |phase| phase.elements.as_slice());
        (body.len() + phase.len()).hash(state);
        for item in body {
            item.hash(state);
        }
        for item in phase {
            item.hash(state);
        }
    }
}

impl<T> Default for Slices<T> {
    fn default() -> Self {
        Self {
            body: SliceBody::Empty,
            phase: None,
        }
    }
}

impl<T> Slices<T> {
    #[inline]
    fn body_elements(&self) -> &[T] {
        match &self.body {
            SliceBody::Empty => &[],
            SliceBody::Owned(body) => body.elements.as_slice(),
            SliceBody::Packed { slab, entry } => slab.elements(*entry),
        }
    }

    pub fn is_body_packed(&self) -> bool {
        match &self.body {
            SliceBody::Empty | SliceBody::Packed { .. } => true,
            SliceBody::Owned(body) => body.elements.is_empty(),
        }
    }
}

impl<T: Eq + Hash + Clone> Slices<T> {
    pub fn share_body(&mut self) {
        let Some(phase) = self.phase.take() else {
            return;
        };
        if phase.elements.is_empty() {
            return;
        }
        assert!(
            matches!(self.body, SliceBody::Empty),
            "body operands already shared"
        );
        let mut block = *phase;
        block.elements.shrink_to_fit();
        block.spans.shrink_to_fit();
        block.index.shrink_to_fit();
        self.body = SliceBody::Owned(Arc::new(block));
    }

    pub fn get(&self, span: Span) -> &[T] {
        if span.len == 0 {
            return &[];
        }
        let body_len = self.body_elements().len();
        if (span.start as usize) < body_len {
            match &self.body {
                SliceBody::Empty => unreachable!("body_len > 0"),
                SliceBody::Owned(body) => body.get(span, 0),
                SliceBody::Packed { slab, entry } => slab.get(*entry, span),
            }
        } else {
            self.phase
                .as_deref()
                .expect("phase slice exists")
                .get(span, body_len)
        }
    }

    fn sequence_hash(elements: impl Iterator<Item = Option<T>>) -> Option<(u64, usize)> {
        use std::hash::Hasher;
        let mut hash = arena::BuildIndexHasher.build_hasher();
        let mut len = 0usize;
        for element in elements {
            element?.hash(&mut hash);
            len += 1;
        }
        len.hash(&mut hash);
        Some((hash.finish(), len))
    }

    pub fn find(&self, elements: &[T]) -> Option<Span> {
        self.find_mapped(elements.iter().cloned().map(Some))
    }

    // Project borrowed operands twice, first for hashing and then for full
    // collision checks. A missing projection cannot match a stored element.
    pub fn find_mapped(&self, elements: impl Iterator<Item = Option<T>> + Clone) -> Option<Span> {
        let (hash, len) = Self::sequence_hash(elements.clone())?;
        if len == 0 {
            return Some(Span::EMPTY);
        }
        let in_body = match &self.body {
            SliceBody::Empty => None,
            SliceBody::Owned(body) => body
                .index
                .find(hash, |id| {
                    body.get(body.spans[id as usize], 0)
                        .iter()
                        .cloned()
                        .map(Some)
                        .eq(elements.clone())
                })
                .map(|id| body.spans[id as usize]),
            SliceBody::Packed { slab, entry } => {
                let spans = slab.spans(*entry);
                slab.find(*entry, hash, |id| {
                    slab.get(*entry, spans[id as usize])
                        .iter()
                        .cloned()
                        .map(Some)
                        .eq(elements.clone())
                })
                .map(|id| spans[id as usize])
            }
        };
        if in_body.is_some() {
            return in_body;
        }
        let phase = self.phase.as_deref()?;
        let offset = self.body_elements().len();
        phase
            .index
            .find(hash, |id| {
                phase
                    .get(phase.spans[id as usize], offset)
                    .iter()
                    .cloned()
                    .map(Some)
                    .eq(elements.clone())
            })
            .map(|id| phase.spans[id as usize])
    }

    pub fn intern(&mut self, elements: &[T]) -> Span {
        if elements.is_empty() {
            return Span { start: 0, len: 0 };
        }
        let (hash, _) =
            Self::sequence_hash(elements.iter().cloned().map(Some)).expect("complete slice");
        match &self.body {
            SliceBody::Empty => {}
            SliceBody::Owned(body) => {
                if let Some(id) = body
                    .index
                    .find(hash, |id| body.get(body.spans[id as usize], 0) == elements)
                {
                    return body.spans[id as usize];
                }
            }
            SliceBody::Packed { slab, entry } => {
                let spans = slab.spans(*entry);
                if let Some(id) = slab.find(*entry, hash, |id| {
                    slab.get(*entry, spans[id as usize]) == elements
                }) {
                    return spans[id as usize];
                }
            }
        }
        let offset = self.body_elements().len();
        let phase = self
            .phase
            .get_or_insert_with(|| Box::new(OperandBlock::default()));
        if !phase.spans.is_empty()
            && let Some(id) = phase.index.find(hash, |id| {
                phase.get(phase.spans[id as usize], offset) == elements
            })
        {
            return phase.spans[id as usize];
        }
        let span = Span {
            start: u32::try_from(offset + phase.elements.len())
                .expect("machine proof operands exceed 32-bit addressing"),
            len: u32::try_from(elements.len()).expect("operand list exceeds 32-bit addressing"),
        };
        phase.elements.extend_from_slice(elements);
        phase.spans.push(span);
        phase.index.append(hash);
        span
    }

    pub fn pack_wave<'a>(slices_iter: impl Iterator<Item = &'a mut Self>)
    where
        T: 'a,
    {
        let mut items: Vec<&'a mut Self> = slices_iter.collect();
        if items.iter().all(|item| item.is_body_packed()) {
            return;
        }
        let mut entries: Vec<PackedSliceMeta> = Vec::new();
        let mut elements: Vec<T> = Vec::new();
        let mut spans: Vec<Span> = Vec::new();
        let mut hashes: Vec<u64> = Vec::new();
        let mut buckets: Vec<u32> = Vec::new();
        let mut previous: Vec<u32> = Vec::new();
        let mut shared_arcs: FlatFnvMap<usize, u32> = FlatFnvMap::default();
        let mut pending: Vec<(usize, u32)> = Vec::new();

        for (slot, item) in items.iter_mut().enumerate() {
            let SliceBody::Owned(arc) = &item.body else {
                continue;
            };
            if arc.elements.is_empty() {
                item.body = SliceBody::Empty;
                continue;
            }
            let ptr = Arc::as_ptr(arc) as usize;
            if let Some(&existing_entry) = shared_arcs.get(ptr) {
                item.body = SliceBody::Empty;
                pending.push((slot, existing_entry));
                continue;
            }
            let is_shared = Arc::strong_count(arc) > 1;
            let entry_index =
                u32::try_from(entries.len()).expect("slice wave slab entry count fits in u32");
            let elements_start =
                u32::try_from(elements.len()).expect("slice wave slab elements offset fits in u32");
            let elements_len = u32::try_from(arc.elements.len())
                .expect("slice wave slab elements len fits in u32");
            let spans_start =
                u32::try_from(spans.len()).expect("slice wave slab spans offset fits in u32");
            let spans_len =
                u32::try_from(arc.spans.len()).expect("slice wave slab spans len fits in u32");
            let buckets_start =
                u32::try_from(buckets.len()).expect("slice wave slab buckets offset fits in u32");
            let buckets_len = u32::try_from(arc.index.buckets.len())
                .expect("slice wave slab buckets len fits in u32");
            let previous_start =
                u32::try_from(previous.len()).expect("slice wave slab previous offset fits in u32");

            let taken = std::mem::replace(&mut item.body, SliceBody::Empty);
            if let SliceBody::Owned(arc) = taken {
                match Arc::try_unwrap(arc) {
                    Ok(block) => {
                        elements.extend(block.elements);
                        spans.extend(block.spans);
                        hashes.extend(block.index.hashes);
                        if buckets_len > 0 {
                            buckets.extend(block.index.buckets);
                            previous.extend(block.index.previous);
                        }
                    }
                    Err(still_shared) => {
                        elements.extend(still_shared.elements.iter().cloned());
                        spans.extend_from_slice(&still_shared.spans);
                        hashes.extend_from_slice(&still_shared.index.hashes);
                        if buckets_len > 0 {
                            buckets.extend_from_slice(&still_shared.index.buckets);
                            previous.extend_from_slice(&still_shared.index.previous);
                        }
                    }
                }
            }
            entries.push(PackedSliceMeta {
                elements_start,
                elements_len,
                spans_start,
                spans_len,
                buckets_start,
                buckets_len,
                previous_start,
            });
            if is_shared {
                shared_arcs.insert(ptr, entry_index);
            }
            pending.push((slot, entry_index));
        }

        if pending.is_empty() {
            return;
        }
        let slab = Arc::new(PackedSliceSlab {
            entries: entries.into_boxed_slice(),
            elements: elements.into_boxed_slice(),
            spans: spans.into_boxed_slice(),
            hashes: hashes.into_boxed_slice(),
            buckets: buckets.into_boxed_slice(),
            previous: previous.into_boxed_slice(),
        });
        for (slot, entry) in pending {
            items[slot].body = SliceBody::Packed {
                slab: Arc::clone(&slab),
                entry,
            };
        }
    }
}

/// Visit children before their parent without depending on the Rust call stack.
/// The same growing work vectors serve every node of a single expression.
#[cold]
pub(super) fn postorder<T: Copy, R>(
    root: T,
    mut children: impl FnMut(T, &mut Vec<T>),
    mut finish: impl FnMut(T, &mut Vec<R>, usize) -> R,
) -> R {
    enum Work<T> {
        Visit(T),
        Finish(T, usize),
    }
    let mut result = Vec::new();
    let mut next = Vec::new();
    children(root, &mut next);
    if next.is_empty() {
        return finish(root, &mut result, 0);
    }
    let mut work = Vec::with_capacity(1 + next.len());
    work.push(Work::Finish(root, next.len()));
    work.extend(next.drain(..).rev().map(Work::Visit));
    while let Some(job) = work.pop() {
        match job {
            Work::Visit(node) => {
                children(node, &mut next);
                let count = next.len();
                if count == 0 {
                    let value = finish(node, &mut result, 0);
                    result.push(value);
                } else {
                    work.push(Work::Finish(node, count));
                    work.extend(next.drain(..).rev().map(Work::Visit));
                }
            }
            Work::Finish(node, count) => {
                let value = finish(node, &mut result, count);
                result.push(value);
            }
        }
    }
    result.pop().expect("a root always contributes one row")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flat_bucket_index_handles_hash_collisions_and_growth() {
        let mut index = Index::default();
        let mut values = Vec::new();
        // Force both exact hash collisions and bucket-mask collisions across multiple rehashes.
        for item in 0u32..48 {
            let hash = if item % 4 == 0 {
                0xdead_beef
            } else {
                u64::from(item) * 16 + 3
            };
            assert!(index.find(hash, |id| values[id as usize] == item).is_none());
            values.push(item);
            let id = index.append(hash);
            assert_eq!(id, item);
        }
        assert!(index.buckets.len() >= 64);
        for item in 0u32..48 {
            let hash = if item % 4 == 0 {
                0xdead_beef
            } else {
                u64::from(item) * 16 + 3
            };
            assert_eq!(
                index.find(hash, |id| values[id as usize] == item),
                Some(item)
            );
            assert_eq!(index.find(hash, |id| values[id as usize] == 999), None);
        }
    }

    #[test]
    fn rows_and_slices_share_body_wave_pack_and_deduplicate_across_boundary() {
        let mut rows_a = Rows::default();
        let a = rows_a.intern("alpha");
        let b = rows_a.intern("beta");
        assert_eq!(rows_a.intern("alpha"), a);
        rows_a.share_body();
        let mut rows_b = Rows::default();
        for idx in 0..16 {
            rows_b.intern(if idx % 2 == 0 { "even" } else { "odd" });
        }
        rows_b.share_body();
        let hash_a = arena::BuildIndexHasher.hash_one(&rows_a);
        let hash_b = arena::BuildIndexHasher.hash_one(&rows_b);

        Rows::pack_wave([&mut rows_a, &mut rows_b].into_iter());
        assert!(rows_a.is_body_packed());
        assert!(rows_b.is_body_packed());
        assert_eq!(arena::BuildIndexHasher.hash_one(&rows_a), hash_a);
        assert_eq!(arena::BuildIndexHasher.hash_one(&rows_b), hash_b);
        assert!(rows_a.phase.is_none());
        // Interning an existing body element keeps phase lazily unallocated.
        assert_eq!(rows_a.intern("alpha"), a);
        assert!(rows_a.phase.is_none());

        let c = rows_a.intern("gamma");
        assert_eq!(rows_a.intern("alpha"), a);
        assert_eq!(rows_a.intern("beta"), b);
        assert_eq!(rows_a.intern("gamma"), c);
        assert_eq!(*rows_a.get(a), "alpha");
        assert_eq!(*rows_a.get(c), "gamma");

        let mut slices = Slices::default();
        assert_eq!(slices.intern(&[] as &[u32]), Span::EMPTY);
        let s1 = slices.intern(&[1u32, 2, 3]);
        slices.share_body();
        let slice_hash = arena::BuildIndexHasher.hash_one(&slices);
        Slices::pack_wave([&mut slices].into_iter());
        assert!(slices.is_body_packed());
        assert_eq!(arena::BuildIndexHasher.hash_one(&slices), slice_hash);
        assert_eq!(slices.intern(&[1u32, 2, 3]), s1);
        assert!(slices.phase.is_none());
        let s2 = slices.intern(&[4u32, 5]);
        assert_eq!(slices.intern(&[4u32, 5]), s2);
        assert_eq!(slices.get(s1), &[1, 2, 3]);
        assert_eq!(slices.get(s2), &[4, 5]);
    }
}
