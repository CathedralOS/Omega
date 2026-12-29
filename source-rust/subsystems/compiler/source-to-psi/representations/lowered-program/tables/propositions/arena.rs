// Support module for `propositions`: provides the machine-local hash-consed
// `Rows<T>`, deduplicated `Slices<T>`, parallel `SharedColumn<T>`, and the
// stack-safe `postorder` traversal backing `MachinePropositions`. Every
// hash match is verified with full equality so collisions never alias rows.
use std::hash::{BuildHasher, Hash};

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
        if self.buckets.is_empty() {
            for (slot, &stored) in self.hashes.iter().enumerate() {
                if stored == hash && equal(slot as u32) {
                    return Some(slot as u32);
                }
            }
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut id = self.buckets[(hash as usize) & mask];
        while id != EMPTY_SLOT {
            let slot = id as usize;
            if self.hashes[slot] == hash && equal(id) {
                return Some(id);
            }
            id = self.previous[slot];
        }
        None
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

#[derive(Debug, Clone)]
pub(super) struct Rows<T> {
    body: Option<std::sync::Arc<RowBlock<T>>>,
    phase: RowBlock<T>,
}
impl<T: Hash> Hash for Rows<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let total_row_count =
            self.body.as_ref().map_or(0, |body| body.values.len()) + self.phase.values.len();
        total_row_count.hash(state);
        if let Some(body) = &self.body {
            for item in &body.values {
                item.hash(state);
            }
        }
        for item in &self.phase.values {
            item.hash(state);
        }
    }
}

impl<T> Default for Rows<T> {
    fn default() -> Self {
        Self {
            body: None,
            phase: Default::default(),
        }
    }
}

impl<T: Eq + Hash> Rows<T> {
    pub fn share_body(&mut self) {
        if self.phase.values.is_empty() {
            return;
        }
        assert!(self.body.is_none(), "body rows already shared");
        let mut block = std::mem::take(&mut self.phase);
        block.values.shrink_to_fit();
        block.index.shrink_to_fit();
        self.body = Some(std::sync::Arc::new(block));
    }
    pub fn find(&self, value: &T) -> Option<u32> {
        let hash = arena::BuildIndexHasher.hash_one(value);
        let offset = if let Some(body) = &self.body {
            if let Some(id) = body
                .index
                .find(hash, |id| &body.values[id as usize] == value)
            {
                return Some(id);
            }
            body.values.len()
        } else {
            0
        };
        self.phase
            .index
            .find(hash, |id| &self.phase.values[id as usize] == value)
            .map(|local| u32::try_from(offset + local as usize).expect("valid row"))
    }

    pub fn intern(&mut self, value: T) -> u32 {
        let hash = arena::BuildIndexHasher.hash_one(&value);
        let offset = if let Some(body) = &self.body {
            if let Some(id) = body
                .index
                .find(hash, |id| body.values[id as usize] == value)
            {
                return id;
            }
            body.values.len()
        } else {
            0
        };
        let local = if self.phase.values.is_empty() {
            self.phase.values.push(value);
            self.phase.index.append(hash)
        } else {
            self.phase
                .index
                .find(hash, |id| self.phase.values[id as usize] == value)
                .unwrap_or_else(|| {
                    self.phase.values.push(value);
                    self.phase.index.append(hash)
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
        let offset = if let Some(body) = &self.body {
            if let Some(id) = body
                .index
                .find(hash, |id| &body.values[id as usize] == value)
            {
                return id;
            }
            body.values.len()
        } else {
            0
        };
        let local = if self.phase.values.is_empty() {
            self.phase.values.push(value.clone());
            self.phase.index.append(hash)
        } else {
            self.phase
                .index
                .find(hash, |id| &self.phase.values[id as usize] == value)
                .unwrap_or_else(|| {
                    self.phase.values.push(value.clone());
                    self.phase.index.append(hash)
                })
        };
        u32::try_from(offset + local as usize)
            .expect("machine proof arena exceeds 32-bit addressing")
    }
    pub fn get(&self, id: u32) -> &T {
        let id = id as usize;
        match &self.body {
            Some(body) if id < body.values.len() => &body.values[id],
            Some(body) => &self.phase.values[id - body.values.len()],
            None => &self.phase.values[id],
        }
    }
    pub fn len(&self) -> usize {
        self.body.as_ref().map_or(0, |body| body.values.len()) + self.phase.values.len()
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

/// Dense metadata column indexed by `Rows` IDs, sharing its frozen body prefix
/// across clones just like `Rows` and `Slices`.
#[derive(Debug, Clone)]
pub(super) struct SharedColumn<T> {
    body: Option<std::sync::Arc<Vec<T>>>,
    phase: Vec<T>,
}

impl<T: Hash> Hash for SharedColumn<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let total_row_count = self.body.as_ref().map_or(0, |body| body.len()) + self.phase.len();
        total_row_count.hash(state);
        if let Some(body) = &self.body {
            for item in body.iter() {
                item.hash(state);
            }
        }
        for item in &self.phase {
            item.hash(state);
        }
    }
}

impl<T> Default for SharedColumn<T> {
    fn default() -> Self {
        Self {
            body: None,
            phase: Vec::new(),
        }
    }
}

impl<T: Copy> SharedColumn<T> {
    pub fn share_body(&mut self) {
        if self.phase.is_empty() {
            return;
        }
        assert!(self.body.is_none(), "body column already shared");
        let mut block = std::mem::take(&mut self.phase);
        block.shrink_to_fit();
        self.body = Some(std::sync::Arc::new(block));
    }

    pub fn len(&self) -> usize {
        self.body.as_ref().map_or(0, |body| body.len()) + self.phase.len()
    }

    pub fn push(&mut self, value: T) {
        self.phase.push(value);
    }

    pub fn get(&self, id: u32) -> Option<T> {
        let id = id as usize;
        match &self.body {
            Some(body) if id < body.len() => Some(body[id]),
            Some(body) => self.phase.get(id - body.len()).copied(),
            None => self.phase.get(id).copied(),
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

#[derive(Debug, Clone)]
pub(super) struct Slices<T> {
    body: Option<std::sync::Arc<OperandBlock<T>>>,
    phase: OperandBlock<T>,
}
impl<T: Hash> Hash for Slices<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let total_row_count =
            self.body.as_ref().map_or(0, |body| body.elements.len()) + self.phase.elements.len();
        total_row_count.hash(state);
        if let Some(body) = &self.body {
            for item in &body.elements {
                item.hash(state);
            }
        }
        for item in &self.phase.elements {
            item.hash(state);
        }
    }
}

impl<T> Default for Slices<T> {
    fn default() -> Self {
        Self {
            body: None,
            phase: Default::default(),
        }
    }
}
impl<T: Eq + Hash + Clone> Slices<T> {
    pub fn share_body(&mut self) {
        if self.phase.elements.is_empty() {
            return;
        }
        assert!(self.body.is_none(), "body operands already shared");
        let mut block = std::mem::take(&mut self.phase);
        block.elements.shrink_to_fit();
        block.spans.shrink_to_fit();
        block.index.shrink_to_fit();
        self.body = Some(std::sync::Arc::new(block));
    }
    pub fn get(&self, span: Span) -> &[T] {
        if span.len == 0 {
            return &[];
        }
        match &self.body {
            Some(body) if (span.start as usize) < body.elements.len() => body.get(span, 0),
            Some(body) => self.phase.get(span, body.elements.len()),
            None => self.phase.get(span, 0),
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
        let probe = |block: &OperandBlock<T>| {
            block
                .index
                .find(hash, |id| {
                    self.get(block.spans[id as usize])
                        .iter()
                        .cloned()
                        .map(Some)
                        .eq(elements.clone())
                })
                .map(|id| block.spans[id as usize])
        };
        self.body
            .as_deref()
            .and_then(probe)
            .or_else(|| probe(&self.phase))
    }

    pub fn intern(&mut self, elements: &[T]) -> Span {
        if elements.is_empty() {
            return Span { start: 0, len: 0 };
        }
        let (hash, _) =
            Self::sequence_hash(elements.iter().cloned().map(Some)).expect("complete slice");
        let offset = if let Some(body) = &self.body {
            if let Some(id) = body
                .index
                .find(hash, |id| body.get(body.spans[id as usize], 0) == elements)
            {
                return body.spans[id as usize];
            }
            body.elements.len()
        } else {
            0
        };
        if !self.phase.spans.is_empty()
            && let Some(id) = self.phase.index.find(hash, |id| {
                self.phase.get(self.phase.spans[id as usize], offset) == elements
            })
        {
            return self.phase.spans[id as usize];
        }
        let span = Span {
            start: u32::try_from(offset + self.phase.elements.len())
                .expect("machine proof operands exceed 32-bit addressing"),
            len: u32::try_from(elements.len()).expect("operand list exceeds 32-bit addressing"),
        };
        self.phase.elements.extend_from_slice(elements);
        self.phase.spans.push(span);
        self.phase.index.append(hash);
        span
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
    fn rows_and_slices_share_body_and_deduplicate_across_boundary() {
        let mut rows = Rows::default();
        let a = rows.intern("alpha");
        let b = rows.intern("beta");
        assert_eq!(rows.intern("alpha"), a);
        rows.share_body();
        let c = rows.intern("gamma");
        assert_eq!(rows.intern("alpha"), a);
        assert_eq!(rows.intern("beta"), b);
        assert_eq!(rows.intern("gamma"), c);
        assert_eq!(*rows.get(a), "alpha");
        assert_eq!(*rows.get(c), "gamma");

        let mut slices = Slices::default();
        assert_eq!(slices.intern(&[] as &[u32]), Span::EMPTY);
        let s1 = slices.intern(&[1u32, 2, 3]);
        slices.share_body();
        assert_eq!(slices.intern(&[1u32, 2, 3]), s1);
        let s2 = slices.intern(&[4u32, 5]);
        assert_eq!(slices.intern(&[4u32, 5]), s2);
        assert_eq!(slices.get(s1), &[1, 2, 3]);
        assert_eq!(slices.get(s2), &[4, 5]);
    }
}
