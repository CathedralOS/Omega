// We represent content-algebra projections (`ContentProjectionScalar`,
// `ContentProjectionExpression`), versioned structural place paths
// (`ContentStructuralPlace`, `ContentPlaceSegment`), separated content terms
// (`ContentTerm`), and canonicalized conservation equations
// (`ContentConservation`), along with their deterministic FNV-1a report
// fingerprints.
//
// Two invariants keep canonicalization and traversal well-behaved:
// - `ContentTerm::separate` flattens nested `Separate` operands, sorts them,
//   and rejects arity < 2 or duplicates so duplicate authority cannot be
//   hidden under nesting. `ContentConservation::new` orders `left <= right`
//   so symmetric equations share one representation.
// - `ContentProjectionScalar` is recursive via `Box<Self>`, so derived
//   `Clone`/`PartialEq`/`Ord`/`Hash`/`Drop` would blow a 1 MiB stack on deep
//   expressions. Every tree walk runs recursively up to `INLINE_DEPTH` (32)
//   with zero heap allocation, then switches to a `#[cold]` iterative `Vec`
//   worklist (:BoundedScalarWalk).

// Unit tests for canonicalization, place-context validation, and streaming
// fingerprint bytes live in the sibling `tests.rs`; 32,768-deep 1 MiB stack
// stress tests live in `tests/expression_clone.rs`.

use crate::{ContentDomainId, PlaceId, PropositionError, StructuralPlaceKind};
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ContentAlgebra {
    pub kind: ContentAlgebraKind,
    pub parameter: Arc<str>, // Must be non-empty; checked by `ContentConservation::validate`.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ContentAlgebraKind {
    IntervalSet,
    Quantity,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ContentProjectionIdentity {
    pub domain: ContentDomainId,
    pub projection_report_fingerprint: u64, // Must be non-zero; checked by `validate_projection_leaf`.
}

#[derive(Debug, record_storage::Record)]
pub enum ContentProjectionScalar {
    SubjectField(Vec<Arc<str>>),
    RuntimeScalarEmbedding(Vec<Arc<str>>),
    Natural(Arc<str>),
    Successor(Box<Self>),
    Add(Box<Self>, Box<Self>),
    Subtract(Box<Self>, Box<Self>),
    Multiply(Box<Self>, Box<Self>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ContentProjectionExpression {
    IntervalSet(Vec<(ContentProjectionScalar, ContentProjectionScalar)>),
    Quantity(ContentProjectionScalar),
}

// :BoundedScalarWalk
// Keep shallow scalar trees (depth <= 32) on the call stack with zero heap
// allocation, and hand deeper trees off to a `#[cold]` iterative worklist so
// 32k-deep expressions cannot overflow a 1 MiB thread stack.
const INLINE_DEPTH: u8 = 32;

const fn content_projection_scalar_rank(scalar: &ContentProjectionScalar) -> u8 {
    match scalar {
        ContentProjectionScalar::SubjectField(_) => 0,
        ContentProjectionScalar::RuntimeScalarEmbedding(_) => 1,
        ContentProjectionScalar::Natural(_) => 2,
        ContentProjectionScalar::Successor(_) => 3,
        ContentProjectionScalar::Add(_, _) => 4,
        ContentProjectionScalar::Subtract(_, _) => 5,
        ContentProjectionScalar::Multiply(_, _) => 6,
    }
}

#[inline]
const fn is_content_projection_scalar_leaf(scalar: &ContentProjectionScalar) -> bool {
    matches!(
        scalar,
        ContentProjectionScalar::SubjectField(_)
            | ContentProjectionScalar::RuntimeScalarEmbedding(_)
            | ContentProjectionScalar::Natural(_)
    )
}

// :BoundedScalarWalk
#[cold]
fn clone_nested_content_projection_scalar(
    root: &ContentProjectionScalar,
) -> ContentProjectionScalar {
    use ContentProjectionScalar::*;
    let mut pending = Vec::new();
    let mut copies = Vec::new();
    let mut next = (root, false);
    loop {
        let (node, visited) = next;
        if !visited {
            match node {
                SubjectField(_) | RuntimeScalarEmbedding(_) | Natural(_) => {}
                Successor(inner) => {
                    pending.push((node, true));
                    next = (inner.as_ref(), false);
                    continue;
                }
                Add(left, right) | Subtract(left, right) | Multiply(left, right) => {
                    pending.push((node, true));
                    pending.push((left.as_ref(), false));
                    next = (right.as_ref(), false);
                    continue;
                }
            }
        }
        let copy = match node {
            SubjectField(path) => SubjectField(path.clone()),
            RuntimeScalarEmbedding(path) => RuntimeScalarEmbedding(path.clone()),
            Natural(value) => Natural(value.clone()),
            Successor(_) => Successor(Box::new(copies.pop().expect("visited child before parent"))),
            Add(_, _) => Add(
                Box::new(copies.pop().expect("visited left child before parent")),
                Box::new(copies.pop().expect("visited right child before parent")),
            ),
            Subtract(_, _) => Subtract(
                Box::new(copies.pop().expect("visited left child before parent")),
                Box::new(copies.pop().expect("visited right child before parent")),
            ),
            Multiply(_, _) => Multiply(
                Box::new(copies.pop().expect("visited left child before parent")),
                Box::new(copies.pop().expect("visited right child before parent")),
            ),
        };
        let Some(item) = pending.pop() else {
            return copy;
        };
        copies.push(copy);
        next = item;
    }
}

fn clone_content_projection_scalar_bounded(
    scalar: &ContentProjectionScalar,
    depth: u8,
) -> ContentProjectionScalar {
    use ContentProjectionScalar::*;
    if depth == 0 {
        return clone_nested_content_projection_scalar(scalar);
    }
    let next_depth = depth - 1;
    match scalar {
        SubjectField(path) => SubjectField(path.clone()),
        RuntimeScalarEmbedding(path) => RuntimeScalarEmbedding(path.clone()),
        Natural(value) => Natural(value.clone()),
        Successor(inner) => Successor(Box::new(clone_content_projection_scalar_bounded(
            inner, next_depth,
        ))),
        Add(left, right) => Add(
            Box::new(clone_content_projection_scalar_bounded(left, next_depth)),
            Box::new(clone_content_projection_scalar_bounded(right, next_depth)),
        ),
        Subtract(left, right) => Subtract(
            Box::new(clone_content_projection_scalar_bounded(left, next_depth)),
            Box::new(clone_content_projection_scalar_bounded(right, next_depth)),
        ),
        Multiply(left, right) => Multiply(
            Box::new(clone_content_projection_scalar_bounded(left, next_depth)),
            Box::new(clone_content_projection_scalar_bounded(right, next_depth)),
        ),
    }
}

impl Clone for ContentProjectionScalar {
    #[inline]
    fn clone(&self) -> Self {
        clone_content_projection_scalar_bounded(self, INLINE_DEPTH)
    }
}

// :BoundedScalarWalk
#[cold]
fn eq_content_projection_scalar_iterative(
    left: &ContentProjectionScalar,
    right: &ContentProjectionScalar,
) -> bool {
    use ContentProjectionScalar::*;
    let mut pending = Vec::new();
    let mut current = (left, right);
    loop {
        let (left, right) = current;
        if std::ptr::eq(left, right) {
            let Some(pair) = pending.pop() else {
                return true;
            };
            current = pair;
            continue;
        }
        let equal = match (left, right) {
            (SubjectField(left_value), SubjectField(right_value))
            | (RuntimeScalarEmbedding(left_value), RuntimeScalarEmbedding(right_value)) => {
                left_value == right_value
            }
            (Natural(left_value), Natural(right_value)) => left_value == right_value,
            (Successor(left_value), Successor(right_value)) => {
                current = (left_value.as_ref(), right_value.as_ref());
                continue;
            }
            (Add(l1, r1), Add(l2, r2))
            | (Subtract(l1, r1), Subtract(l2, r2))
            | (Multiply(l1, r1), Multiply(l2, r2)) => {
                pending.push((r1.as_ref(), r2.as_ref()));
                current = (l1.as_ref(), l2.as_ref());
                continue;
            }
            _ => false,
        };
        if !equal {
            return false;
        }
        let Some(pair) = pending.pop() else {
            return true;
        };
        current = pair;
    }
}

fn eq_content_projection_scalar_bounded(
    left: &ContentProjectionScalar,
    right: &ContentProjectionScalar,
    depth: u8,
) -> bool {
    use ContentProjectionScalar::*;
    if std::ptr::eq(left, right) {
        return true;
    }
    if depth == 0 {
        return eq_content_projection_scalar_iterative(left, right);
    }
    let next_depth = depth - 1;
    match (left, right) {
        (SubjectField(left_value), SubjectField(right_value))
        | (RuntimeScalarEmbedding(left_value), RuntimeScalarEmbedding(right_value)) => {
            left_value == right_value
        }
        (Natural(left_value), Natural(right_value)) => left_value == right_value,
        (Successor(left_value), Successor(right_value)) => {
            eq_content_projection_scalar_bounded(left_value, right_value, next_depth)
        }
        (Add(l1, r1), Add(l2, r2))
        | (Subtract(l1, r1), Subtract(l2, r2))
        | (Multiply(l1, r1), Multiply(l2, r2)) => {
            eq_content_projection_scalar_bounded(l1, l2, next_depth)
                && eq_content_projection_scalar_bounded(r1, r2, next_depth)
        }
        _ => false,
    }
}

impl PartialEq for ContentProjectionScalar {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        eq_content_projection_scalar_bounded(self, other, INLINE_DEPTH)
    }
}

impl Eq for ContentProjectionScalar {}

impl PartialOrd for ContentProjectionScalar {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

// :BoundedScalarWalk
#[cold]
fn cmp_content_projection_scalar_iterative(
    left: &ContentProjectionScalar,
    right: &ContentProjectionScalar,
) -> std::cmp::Ordering {
    use ContentProjectionScalar::*;
    use std::cmp::Ordering;
    let mut pending = Vec::new();
    let mut current = (left, right);
    loop {
        let (left, right) = current;
        if std::ptr::eq(left, right) {
            match pending.pop() {
                Some(pair) => {
                    current = pair;
                    continue;
                }
                None => return Ordering::Equal,
            }
        }
        let rank = content_projection_scalar_rank(left).cmp(&content_projection_scalar_rank(right));
        if rank != Ordering::Equal {
            return rank;
        }
        let order = match (left, right) {
            (SubjectField(left_value), SubjectField(right_value))
            | (RuntimeScalarEmbedding(left_value), RuntimeScalarEmbedding(right_value)) => {
                left_value.cmp(right_value)
            }
            (Natural(left_value), Natural(right_value)) => left_value.cmp(right_value),
            (Successor(left_value), Successor(right_value)) => {
                current = (left_value.as_ref(), right_value.as_ref());
                continue;
            }
            (Add(l1, r1), Add(l2, r2))
            | (Subtract(l1, r1), Subtract(l2, r2))
            | (Multiply(l1, r1), Multiply(l2, r2)) => {
                pending.push((r1.as_ref(), r2.as_ref()));
                current = (l1.as_ref(), l2.as_ref());
                continue;
            }
            _ => unreachable!("matching ranks have identical variants"),
        };
        if order != Ordering::Equal {
            return order;
        }
        match pending.pop() {
            Some(pair) => current = pair,
            None => return Ordering::Equal,
        }
    }
}

fn cmp_content_projection_scalar_bounded(
    left: &ContentProjectionScalar,
    right: &ContentProjectionScalar,
    depth: u8,
) -> std::cmp::Ordering {
    use ContentProjectionScalar::*;
    use std::cmp::Ordering;
    if std::ptr::eq(left, right) {
        return Ordering::Equal;
    }
    if depth == 0 {
        return cmp_content_projection_scalar_iterative(left, right);
    }
    let rank = content_projection_scalar_rank(left).cmp(&content_projection_scalar_rank(right));
    if rank != Ordering::Equal {
        return rank;
    }
    let next_depth = depth - 1;
    match (left, right) {
        (SubjectField(left_value), SubjectField(right_value))
        | (RuntimeScalarEmbedding(left_value), RuntimeScalarEmbedding(right_value)) => {
            left_value.cmp(right_value)
        }
        (Natural(left_value), Natural(right_value)) => left_value.cmp(right_value),
        (Successor(left_value), Successor(right_value)) => {
            cmp_content_projection_scalar_bounded(left_value, right_value, next_depth)
        }
        (Add(l1, r1), Add(l2, r2))
        | (Subtract(l1, r1), Subtract(l2, r2))
        | (Multiply(l1, r1), Multiply(l2, r2)) => {
            cmp_content_projection_scalar_bounded(l1, l2, next_depth)
                .then_with(|| cmp_content_projection_scalar_bounded(r1, r2, next_depth))
        }
        _ => unreachable!("matching ranks have identical variants"),
    }
}

impl Ord for ContentProjectionScalar {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        cmp_content_projection_scalar_bounded(self, other, INLINE_DEPTH)
    }
}

// :BoundedScalarWalk
#[cold]
fn hash_content_projection_scalar_iterative<H: std::hash::Hasher>(
    root: &ContentProjectionScalar,
    state: &mut H,
) {
    use ContentProjectionScalar::*;
    use std::hash::Hash;
    let mut pending = Vec::new();
    let mut current = root;
    loop {
        std::mem::discriminant(current).hash(state);
        match current {
            SubjectField(path) | RuntimeScalarEmbedding(path) => path.hash(state),
            Natural(value) => value.hash(state),
            Successor(inner) => {
                current = inner.as_ref();
                continue;
            }
            Add(left, right) | Subtract(left, right) | Multiply(left, right) => {
                pending.push(right.as_ref());
                current = left.as_ref();
                continue;
            }
        }
        match pending.pop() {
            Some(next) => current = next,
            None => return,
        }
    }
}

fn hash_content_projection_scalar_bounded<H: std::hash::Hasher>(
    scalar: &ContentProjectionScalar,
    state: &mut H,
    depth: u8,
) {
    use ContentProjectionScalar::*;
    use std::hash::Hash;
    if depth == 0 {
        hash_content_projection_scalar_iterative(scalar, state);
        return;
    }
    std::mem::discriminant(scalar).hash(state);
    let next_depth = depth - 1;
    match scalar {
        SubjectField(path) | RuntimeScalarEmbedding(path) => path.hash(state),
        Natural(value) => value.hash(state),
        Successor(inner) => hash_content_projection_scalar_bounded(inner, state, next_depth),
        Add(left, right) | Subtract(left, right) | Multiply(left, right) => {
            hash_content_projection_scalar_bounded(left, state, next_depth);
            hash_content_projection_scalar_bounded(right, state, next_depth);
        }
    }
}

impl std::hash::Hash for ContentProjectionScalar {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        hash_content_projection_scalar_bounded(self, state, INLINE_DEPTH);
    }
}

// :BoundedScalarWalk
// Leaf-only nodes and depth-1 wrappers drop inline; deeper trees replace child
// boxes with an empty `SubjectField` sentinel (zero allocation) and drain them
// iteratively so `Drop` never recurses past depth 1.
#[cold]
fn drop_content_projection_scalar_iterative(root: &mut ContentProjectionScalar) {
    use ContentProjectionScalar::*;
    let mut pending = Vec::new();
    let take_children =
        |node: &mut ContentProjectionScalar, pending: &mut Vec<ContentProjectionScalar>| match node
        {
            SubjectField(_) | RuntimeScalarEmbedding(_) | Natural(_) => {}
            Successor(inner) => {
                if !is_content_projection_scalar_leaf(inner) {
                    pending.push(std::mem::replace(inner.as_mut(), SubjectField(Vec::new())));
                }
            }
            Add(left, right) | Subtract(left, right) | Multiply(left, right) => {
                if !is_content_projection_scalar_leaf(left) {
                    pending.push(std::mem::replace(left.as_mut(), SubjectField(Vec::new())));
                }
                if !is_content_projection_scalar_leaf(right) {
                    pending.push(std::mem::replace(right.as_mut(), SubjectField(Vec::new())));
                }
            }
        };
    take_children(root, &mut pending);
    while let Some(mut node) = pending.pop() {
        take_children(&mut node, &mut pending);
    }
}

impl Drop for ContentProjectionScalar {
    #[inline]
    fn drop(&mut self) {
        use ContentProjectionScalar::*;
        match self {
            SubjectField(_) | RuntimeScalarEmbedding(_) | Natural(_) => {}
            Successor(inner) => {
                if !is_content_projection_scalar_leaf(inner) {
                    drop_content_projection_scalar_iterative(self);
                }
            }
            Add(left, right) | Subtract(left, right) | Multiply(left, right) => {
                if !is_content_projection_scalar_leaf(left)
                    || !is_content_projection_scalar_leaf(right)
                {
                    drop_content_projection_scalar_iterative(self);
                }
            }
        }
    }
}

impl ContentProjectionScalar {
    // :BoundedScalarWalk
    // @Volatile: the byte tags (1..=5, op tags 1..=3) and string framing must
    // match `hash_report_bounded` and the materialized wire bytes pinned in
    // `tests.rs` (`streaming_content_fingerprints_match_materialized_wire_bytes`).
    #[cold]
    fn hash_report_iterative(&self, hash: &mut wire::fnv1a::Fnv1a) {
        let mut pending = Vec::new();
        let mut current = self;
        loop {
            match current {
                Self::SubjectField(path) | Self::RuntimeScalarEmbedding(path) => {
                    hash.byte(if matches!(current, Self::SubjectField(_)) {
                        1
                    } else {
                        2
                    });
                    hash.u64(path.len() as u64);
                    for segment in path {
                        hash.string_framed(segment);
                    }
                }
                Self::Natural(value) => {
                    hash.byte(3);
                    hash.string_framed(value);
                }
                Self::Successor(value) => {
                    hash.byte(4);
                    current = value.as_ref();
                    continue;
                }
                Self::Add(left, right)
                | Self::Subtract(left, right)
                | Self::Multiply(left, right) => {
                    hash.byte(5);
                    hash.byte(match current {
                        Self::Add(_, _) => 1,
                        Self::Subtract(_, _) => 2,
                        Self::Multiply(_, _) => 3,
                        Self::SubjectField(_)
                        | Self::RuntimeScalarEmbedding(_)
                        | Self::Natural(_)
                        | Self::Successor(_) => unreachable!(),
                    });
                    pending.push(right.as_ref());
                    current = left.as_ref();
                    continue;
                }
            }
            match pending.pop() {
                Some(next) => current = next,
                None => return,
            }
        }
    }

    fn hash_report_bounded(&self, hash: &mut wire::fnv1a::Fnv1a, depth: u8) {
        if depth == 0 {
            self.hash_report_iterative(hash);
            return;
        }
        let next_depth = depth - 1;
        match self {
            Self::SubjectField(path) | Self::RuntimeScalarEmbedding(path) => {
                hash.byte(if matches!(self, Self::SubjectField(_)) {
                    1
                } else {
                    2
                });
                hash.u64(path.len() as u64);
                for segment in path {
                    hash.string_framed(segment);
                }
            }
            Self::Natural(value) => {
                hash.byte(3);
                hash.string_framed(value);
            }
            Self::Successor(value) => {
                hash.byte(4);
                value.hash_report_bounded(hash, next_depth);
            }
            Self::Add(left, right) | Self::Subtract(left, right) | Self::Multiply(left, right) => {
                hash.byte(5);
                hash.byte(match self {
                    Self::Add(_, _) => 1,
                    Self::Subtract(_, _) => 2,
                    Self::Multiply(_, _) => 3,
                    Self::SubjectField(_)
                    | Self::RuntimeScalarEmbedding(_)
                    | Self::Natural(_)
                    | Self::Successor(_) => unreachable!(),
                });
                left.hash_report_bounded(hash, next_depth);
                right.hash_report_bounded(hash, next_depth);
            }
        }
    }

    #[inline]
    fn hash_report(&self, hash: &mut wire::fnv1a::Fnv1a) {
        self.hash_report_bounded(hash, INLINE_DEPTH);
    }
}

impl ContentProjectionExpression {
    /// Reports the canonical content projection checked against the published domain.
    pub fn report_fingerprint(&self, algebra: &ContentAlgebra) -> u64 {
        let mut hash = wire::fnv1a::Fnv1a::new();
        hash_fingerprint_algebra(algebra, &mut hash);
        match self {
            Self::IntervalSet(members) => {
                hash.byte(3);
                hash.u64(members.len() as u64);
                for (start, end) in members {
                    start.hash_report(&mut hash);
                    end.hash_report(&mut hash);
                }
            }
            Self::Quantity(magnitude) => {
                hash.byte(2);
                magnitude.hash_report(&mut hash);
            }
        }
        hash.finish()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ContentPlaceVersion {
    Entry,
    Current,
}

// Content records encode case, field, then index in declaration order.
// Service result paths compare and hash fields before cases.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ContentPlaceSegment<const FIELD_FIRST: bool = false> {
    Case(Arc<str>),
    Field(Arc<str>),
    FixedIndex(u64),
}

impl<const FIELD_FIRST: bool> ContentPlaceSegment<FIELD_FIRST> {
    fn ordinal(&self) -> isize {
        match self {
            Self::Case(_) => FIELD_FIRST as isize,
            Self::Field(_) => (!FIELD_FIRST) as isize,
            Self::FixedIndex(_) => 2,
        }
    }
}

impl<const FIELD_FIRST: bool> Ord for ContentPlaceSegment<FIELD_FIRST> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (Self::Case(left), Self::Case(right)) | (Self::Field(left), Self::Field(right)) => {
                left.cmp(right)
            }
            (Self::FixedIndex(left), Self::FixedIndex(right)) => left.cmp(right),
            _ => self.ordinal().cmp(&other.ordinal()),
        }
    }
}

impl<const FIELD_FIRST: bool> PartialOrd for ContentPlaceSegment<FIELD_FIRST> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<const FIELD_FIRST: bool> std::hash::Hash for ContentPlaceSegment<FIELD_FIRST> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        // Rust's derived Hash writes its isize discriminant before the payload.
        self.ordinal().hash(state);
        match self {
            Self::Case(name) | Self::Field(name) => name.hash(state),
            Self::FixedIndex(index) => index.hash(state),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentStructuralPlace<Root = PlaceId> {
    pub version: ContentPlaceVersion,
    pub root: Root,
    pub segments: Vec<ContentPlaceSegment>,
}

impl<Root: record_storage::Record> record_storage::Record for ContentStructuralPlace<Root> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.version, output)?;
        record_storage::Record::write(&self.root, output)?;
        record_storage::Record::write(&self.segments, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Ok(Self {
            version: record_storage::Record::read(input)?,
            root: record_storage::Record::read(input)?,
            segments: record_storage::Record::read(input)?,
        })
    }
}

impl<Root: PartialEq> ContentStructuralPlace<Root> {
    pub fn is_case_alternative(&self, other: &Self) -> bool {
        self.root == other.root
            && self.version == other.version
            && self
                .segments
                .iter()
                .zip(&other.segments)
                .find(|(left, right)| left != right)
                .is_some_and(|(left, right)| {
                    matches!(
                        (left, right),
                        (ContentPlaceSegment::Case(_), ContentPlaceSegment::Case(_))
                    )
                })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ContentTerm {
    Projection {
        projection: ContentProjectionIdentity,
        subject: ContentStructuralPlace,
    },
    Separate(Vec<ContentTerm>),
}

impl ContentTerm {
    pub fn separate(terms: impl IntoIterator<Item = Self>) -> Result<Self, PropositionError> {
        let mut flattened = Vec::new();
        for term in terms {
            match term {
                Self::Separate(children) => flattened.extend(children),
                other => flattened.push(other),
            }
        }
        if flattened.len() < 2 {
            return Err(PropositionError::NonCanonicalContentSeparationArity(
                flattened.len(),
            ));
        }
        if !flattened.is_sorted() {
            flattened.sort_unstable();
        }
        if flattened.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err(PropositionError::NonCanonicalContentSeparationOrder);
        }
        Ok(Self::Separate(flattened))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ContentConservation {
    algebra: ContentAlgebra,
    left: ContentTerm, // Canonicalized so `left <= right` by `ContentConservation::new`.
    right: ContentTerm,
}

impl ContentConservation {
    pub fn new(algebra: ContentAlgebra, left: ContentTerm, right: ContentTerm) -> Self {
        if left <= right {
            Self {
                algebra,
                left,
                right,
            }
        } else {
            Self {
                algebra,
                left: right,
                right: left,
            }
        }
    }

    pub const fn algebra(&self) -> &ContentAlgebra {
        &self.algebra
    }

    pub const fn left(&self) -> &ContentTerm {
        &self.left
    }

    pub const fn right(&self) -> &ContentTerm {
        &self.right
    }

    /// Visit the projection occurrences on both sides, including every separated operand.
    pub fn try_for_each_projection<E>(
        &self,
        mut visit: impl FnMut(ContentProjectionIdentity, &ContentStructuralPlace) -> Result<(), E>,
    ) -> Result<(), E> {
        fn visit_term<E>(
            term: &ContentTerm,
            visit: &mut impl FnMut(ContentProjectionIdentity, &ContentStructuralPlace) -> Result<(), E>,
        ) -> Result<(), E> {
            match term {
                ContentTerm::Projection {
                    projection,
                    subject,
                } => visit(*projection, subject),
                ContentTerm::Separate(terms) => {
                    for (index, child) in terms.iter().enumerate() {
                        match child {
                            ContentTerm::Projection {
                                projection,
                                subject,
                            } => visit(*projection, subject)?,
                            ContentTerm::Separate(_) => {
                                let mut pending: Vec<&ContentTerm> =
                                    terms[index + 1..].iter().rev().collect();
                                pending.push(child);
                                while let Some(next) = pending.pop() {
                                    match next {
                                        ContentTerm::Projection {
                                            projection,
                                            subject,
                                        } => visit(*projection, subject)?,
                                        ContentTerm::Separate(nested) => {
                                            pending.extend(nested.iter().rev())
                                        }
                                    }
                                }
                                return Ok(());
                            }
                        }
                    }
                    Ok(())
                }
            }
        }
        visit_term(self.left(), &mut visit)?;
        visit_term(self.right(), &mut visit)
    }

    pub fn report_fingerprint(
        &self,
        place_kind: impl Fn(PlaceId) -> Option<StructuralPlaceKind>,
    ) -> Option<u64> {
        let mut hash = wire::fnv1a::Fnv1a::new();
        hash.bytes(b"content-conservation-v1");
        hash_fingerprint_algebra(self.algebra(), &mut hash);
        hash_fingerprint_term(self.left(), &place_kind, &mut hash)?;
        hash_fingerprint_term(self.right(), &place_kind, &mut hash)?;
        Some(hash.finish())
    }

    pub(crate) fn validate(&self) -> Result<(), PropositionError> {
        if self.algebra.parameter.is_empty() {
            return Err(PropositionError::EmptyContentAlgebraParameter);
        }
        if self.left > self.right {
            return Err(PropositionError::NonCanonicalContentEquationOrder);
        }
        validate_term(&self.left)?;
        validate_term(&self.right)
    }
}

// @Volatile: algebra kind tags (IntervalSet = 3, Quantity = 2) and term
// tags in `hash_fingerprint_term` are pinned by published domain reports and
// `tests.rs`.
fn hash_fingerprint_algebra(algebra: &ContentAlgebra, hash: &mut wire::fnv1a::Fnv1a) {
    hash.byte(match algebra.kind {
        ContentAlgebraKind::IntervalSet => 3,
        ContentAlgebraKind::Quantity => 2,
    });
    hash.string_framed(&algebra.parameter);
}

fn hash_fingerprint_term(
    term: &ContentTerm,
    place_kind: &impl Fn(PlaceId) -> Option<StructuralPlaceKind>,
    hash: &mut wire::fnv1a::Fnv1a,
) -> Option<()> {
    match term {
        ContentTerm::Projection {
            projection,
            subject,
        } => {
            hash.byte(1);
            hash.u32(u32::try_from(projection.domain.get()).ok()?);
            hash.u64(projection.projection_report_fingerprint);
            hash.byte(match subject.version {
                ContentPlaceVersion::Entry => 1,
                ContentPlaceVersion::Current => 2,
            });
            match place_kind(subject.root)? {
                StructuralPlaceKind::Parameter { position } => {
                    hash.byte(1);
                    hash.u32(position);
                }
                StructuralPlaceKind::Result => hash.byte(3),
                StructuralPlaceKind::OperationResult {
                    producer,
                    structural_type,
                } => {
                    hash.byte(4);
                    hash.u64(producer.get());
                    hash.u64(structural_type.get());
                }
                StructuralPlaceKind::ByteSequenceLiteral { .. }
                | StructuralPlaceKind::BlockParameter { .. }
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. } => return None,
            }
            hash.u64(subject.segments.len() as u64);
            for segment in &subject.segments {
                match segment {
                    ContentPlaceSegment::Case(name) => {
                        hash.byte(3);
                        hash.string_framed(name);
                    }
                    ContentPlaceSegment::Field(name) => {
                        hash.byte(1);
                        hash.string_framed(name);
                    }
                    ContentPlaceSegment::FixedIndex(index) => {
                        hash.byte(2);
                        hash.u64(*index);
                    }
                }
            }
        }
        ContentTerm::Separate(terms) => {
            hash.byte(2);
            hash.u64(terms.len() as u64);
            for term in terms {
                hash_fingerprint_term(term, place_kind, hash)?;
            }
        }
    }
    Some(())
}

#[cfg(test)]
pub fn encode_fingerprint_string(value: &str, output: &mut Vec<u8>) {
    crate::codec_bytes::push_encoded(output, (value.len() as u64).to_le_bytes());
    output.extend_from_slice(value.as_bytes());
}

fn validate_projection_leaf(
    projection: ContentProjectionIdentity,
    subject: &ContentStructuralPlace,
) -> Result<(), PropositionError> {
    if projection.projection_report_fingerprint == 0 {
        return Err(PropositionError::ZeroContentProjectionFingerprint);
    }
    let mut empty_field = false;
    for segment in &subject.segments {
        match segment {
            ContentPlaceSegment::Case(name) => {
                if name.is_empty() {
                    return Err(PropositionError::EmptyContentCaseName);
                }
            }
            ContentPlaceSegment::Field(name) => {
                if name.is_empty() {
                    empty_field = true;
                }
            }
            ContentPlaceSegment::FixedIndex(_) => {}
        }
    }
    if empty_field {
        return Err(PropositionError::EmptyContentFieldName);
    }
    Ok(())
}

fn validate_term(term: &ContentTerm) -> Result<(), PropositionError> {
    match term {
        ContentTerm::Projection {
            projection,
            subject,
        } => validate_projection_leaf(*projection, subject),
        ContentTerm::Separate(terms) => {
            if terms.len() < 2 {
                return Err(PropositionError::NonCanonicalContentSeparationArity(
                    terms.len(),
                ));
            }
            if terms
                .iter()
                .any(|term| matches!(term, ContentTerm::Separate(_)))
            {
                return Err(PropositionError::NestedContentSeparation);
            }
            if terms.windows(2).any(|pair| pair[0] >= pair[1]) {
                return Err(PropositionError::NonCanonicalContentSeparationOrder);
            }
            for child in terms {
                if let ContentTerm::Projection {
                    projection,
                    subject,
                } = child
                {
                    validate_projection_leaf(*projection, subject)?;
                }
            }
            Ok(())
        }
    }
}

#[cfg(test)]
mod tests;
