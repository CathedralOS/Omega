//! Node numbers and slice offsets belong to one machine. An interner compares
//! the complete row after a hash match, including when two hashes collide.
use std::collections::HashMap;
use std::hash::{BuildHasher, Hash};

#[derive(Debug, Clone, Default)]
struct Index {
    heads: HashMap<u64, u32, arena::BuildIndexHasher>,
    previous: Vec<Option<u32>>,
}

impl Index {
    fn find(&self, hash: u64, equal: impl Fn(u32) -> bool) -> Option<u32> {
        let mut next = self.heads.get(&hash).copied();
        while let Some(id) = next {
            if equal(id) {
                return Some(id);
            }
            next = self.previous[id as usize];
        }
        None
    }

    fn append(&mut self, hash: u64) -> u32 {
        let id = u32::try_from(self.previous.len())
            .expect("machine proof arena exceeds 32-bit addressing");
        self.previous.push(self.heads.insert(hash, id));
        id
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
        block.index.previous.shrink_to_fit();
        self.body = Some(std::sync::Arc::new(block));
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
    pub fn get(&self, id: u32) -> &T {
        let id = id as usize;
        match &self.body {
            Some(body) if id < body.values.len() => &body.values[id],
            Some(body) => &self.phase.values[id - body.values.len()],
            None => &self.phase.values[id],
        }
    }
    pub fn len(&self) -> usize {
        self.body.as_ref().map_or(0, |b| b.values.len()) + self.phase.values.len()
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
        self.body.as_ref().map_or(0, |b| b.len()) + self.phase.len()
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
        block.index.previous.shrink_to_fit();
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
    pub fn intern(&mut self, elements: &[T]) -> Span {
        if elements.is_empty() {
            return Span { start: 0, len: 0 };
        }
        let hash = arena::BuildIndexHasher.hash_one(elements);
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
