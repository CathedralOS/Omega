// Postorder term tables: the one wire shape for every recursive Terminal Psi
// term family (scalar terms, integer math terms, propositions, proof terms,
// proof evidence, capacity scalars and static bindings).
//
// A recursive term is encoded as a `u32` entry count followed by its entries in
// postorder. Each entry is the node's row: its form tag and non-recursive
// fields, then one `u32` handle per recursive child, in the child's declared
// order. A handle names an earlier entry of the same table, so nesting depth is
// bounded only by the table's encoded size, and encoding and decoding are loops
// over an explicit stack rather than host-stack recursion
// (`source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#canonical-form`).
//
// The table is a tree, not a DAG: every entry except the roots is the child of
// exactly the next entry that consumes it. The decoder keeps the entries not
// yet consumed on a stack, and a row with `k` children must name exactly the
// top `k` of that stack, in order. A handle to the current or a later entry is
// a forward reference; any other mismatch (a consumed entry, a skipped entry,
// children out of order) is noncanonical. Either refusal rejects the module, so
// one term has exactly one table spelling and decoding re-encodes byte-for-byte.

use crate::CodecError;
use crate::wire::bounded_count;
use crate::wire::{Reader, Writer};

/// Stack-buffered child collector avoiding per-term heap allocation for common
/// small-arity nodes, spilling seamlessly to `Vec` when a node has more than
/// 16 children.
pub struct ChildSink<'term, T> {
    inline: [Option<&'term T>; 4], // Active when `spill.is_empty()`; holds indices `0..len`.
    len: usize,
    spill: Vec<&'term T>, // Takes over once arity exceeds 4; `inline` is ignored while non-empty.
}

impl<'term, T> ChildSink<'term, T> {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [None; 4],
            len: 0,
            spill: Vec::new(),
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.len = 0;
        if !self.spill.is_empty() {
            self.spill.clear();
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn push(&mut self, child: &'term T) {
        if self.spill.is_empty() {
            if self.len < self.inline.len() {
                self.inline[self.len] = Some(child);
                self.len += 1;
                return;
            }
            self.spill.reserve(self.inline.len() * 2);
            for slot in &self.inline[..self.len] {
                if let Some(existing) = *slot {
                    self.spill.push(existing);
                }
            }
        }
        self.spill.push(child);
        self.len += 1;
    }

    #[inline]
    pub fn extend<I>(&mut self, iter: I)
    where
        I: IntoIterator<Item = &'term T>,
    {
        for child in iter {
            self.push(child);
        }
    }

    #[inline]
    fn for_each_rev(&self, mut visitor: impl FnMut(&'term T)) {
        if self.spill.is_empty() {
            for child_index in (0..self.len).rev() {
                if let Some(child) = self.inline[child_index] {
                    visitor(child);
                }
            }
        } else {
            for &child in self.spill.iter().rev() {
                visitor(child);
            }
        }
    }
}

struct SmallU32Stack {
    inline: [u32; 8], // Active when `spill.is_empty()`; holds indices `0..len`.
    len: usize,
    spill: Vec<u32>, // Mirrors full stack once depth exceeds 8.
}

impl SmallU32Stack {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [0; 8],
            len: 0,
            spill: Vec::new(),
        }
    }

    #[inline]
    fn push(&mut self, value: u32) {
        if self.spill.is_empty() {
            if self.len < self.inline.len() {
                self.inline[self.len] = value;
                self.len += 1;
                return;
            }
            self.spill.reserve(self.inline.len() * 2);
            self.spill.extend_from_slice(&self.inline[..self.len]);
        }
        self.spill.push(value);
        self.len += 1;
    }

    #[inline]
    fn drain_tail_to(&mut self, count: usize, writer: &mut Writer) {
        let base = self.len - count;
        writer.reserve(count.saturating_mul(4));
        if self.spill.is_empty() {
            for &handle in &self.inline[base..self.len] {
                writer.u32(handle);
            }
        } else {
            for handle in self.spill.drain(base..) {
                writer.u32(handle);
            }
        }
        self.len = base;
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn as_slice(&self) -> &[u32] {
        if self.spill.is_empty() {
            &self.inline[..self.len]
        } else {
            &self.spill[..self.len]
        }
    }

    #[inline]
    fn truncate(&mut self, new_len: usize) {
        if !self.spill.is_empty() {
            self.spill.truncate(new_len);
        }
        self.len = new_len;
    }
}

enum Step<'term, T> {
    Visit(&'term T),
    Emit(&'term T, u32),
}

impl<T> Clone for Step<'_, T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Step<'_, T> {}

struct SmallStepStack<'term, T> {
    inline: [Option<Step<'term, T>>; 8], // Active when `spill.is_empty()`; holds indices `0..len`.
    len: usize,
    spill: Vec<Step<'term, T>>, // Mirrors full traversal stack once depth exceeds 8.
}

impl<'term, T> SmallStepStack<'term, T> {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [None; 8],
            len: 0,
            spill: Vec::new(),
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn push(&mut self, step: Step<'term, T>) {
        if self.spill.is_empty() {
            if self.len < self.inline.len() {
                self.inline[self.len] = Some(step);
                self.len += 1;
                return;
            }
            self.spill.reserve(self.inline.len() * 2);
            for slot in &self.inline[..self.len] {
                if let Some(existing) = *slot {
                    self.spill.push(existing);
                }
            }
        }
        self.spill.push(step);
        self.len += 1;
    }

    #[inline]
    fn pop(&mut self) -> Option<Step<'term, T>> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        if self.spill.is_empty() {
            self.inline[self.len]
        } else {
            self.spill.pop()
        }
    }
}

/// Each term family supplies the fields in one row. The table writer assigns the child indices.
pub trait TermEncoding: Sized {
    type Term;
    /// Names the family in refusals.
    const LABEL: &'static str;

    /// Returns `true` when `term` is guaranteed to have zero recursive children,
    /// allowing the encoder to bypass traversal stack initialization completely.
    #[inline]
    fn is_leaf(_term: &Self::Term) -> bool {
        false
    }

    /// Pushes this node's recursive children in declared order.
    fn children<'term>(term: &'term Self::Term, children: &mut ChildSink<'term, Self::Term>);

    /// Writes this node's row without its child handles.
    fn write_row(term: &Self::Term, writer: &mut Writer) -> Result<(), CodecError>;

    /// Reads one row's fields and takes its children with exactly one
    /// `children.take` call.
    fn read_row(
        reader: &mut Reader<'_>,
        children: &mut TableChildren<'_, Self::Term>,
    ) -> Result<Self::Term, CodecError>;
}

/// The completed entries a row may consume while it is decoded.
pub struct TableChildren<'stack, T> {
    pending_rows: &'stack mut SmallU32Stack, // Unconsumed row indices in strictly increasing order; matches `pending_terms` 1:1.
    pending_terms: &'stack mut Vec<T>,       // Decoded subterms awaiting a parent row.
    row: u32, // Current row index; any handle `>= row` is a forward reference.
    label: &'static str,
}

impl<T> TableChildren<'_, T> {
    fn validate_handles(&self, reader: &mut Reader<'_>, count: usize) -> Result<usize, CodecError> {
        let base = self.pending_rows.len().checked_sub(count);
        let row_slice = self.pending_rows.as_slice();
        for position in 0..count {
            let handle = reader.u32()?;
            if handle >= self.row {
                return Err(CodecError::TermTableForwardReference(self.label));
            }
            let expected = base.and_then(|base| row_slice.get(base + position).copied());
            if expected != Some(handle) {
                return Err(CodecError::NonCanonicalTermTable(self.label));
            }
        }
        base.ok_or(CodecError::NonCanonicalTermTable(self.label))
    }

    /// Reads one handle and pops the completed child without allocating a `Vec`.
    pub fn take_one(&mut self, reader: &mut Reader<'_>) -> Result<T, CodecError> {
        let base = self.validate_handles(reader, 1)?;
        self.pending_rows.truncate(base);
        self.pending_terms
            .pop()
            .ok_or(CodecError::NonCanonicalTermTable(self.label))
    }

    /// Reads two handles and pops the two completed children in order without allocating a `Vec`.
    pub fn take_two(&mut self, reader: &mut Reader<'_>) -> Result<(T, T), CodecError> {
        let base = self.validate_handles(reader, 2)?;
        self.pending_rows.truncate(base);
        let right = self
            .pending_terms
            .pop()
            .ok_or(CodecError::NonCanonicalTermTable(self.label))?;
        let left = self
            .pending_terms
            .pop()
            .ok_or(CodecError::NonCanonicalTermTable(self.label))?;
        Ok((left, right))
    }

    /// Reads `count` handles and returns the entries they name, in order.
    pub fn take(&mut self, reader: &mut Reader<'_>, count: usize) -> Result<Vec<T>, CodecError> {
        if count == 0 {
            return Ok(Vec::new());
        }
        let base = self.validate_handles(reader, count)?;
        self.pending_rows.truncate(base);
        Ok(self.pending_terms.drain(base..).collect())
    }
}

/// Encodes `roots` as one table whose unconsumed entries are the roots, in order.
fn encode_term_forest<'term, E: TermEncoding>(
    writer: &mut Writer,
    roots: impl IntoIterator<Item = &'term E::Term>,
) -> Result<(), CodecError>
where
    E::Term: 'term,
{
    encode_rows(
        writer,
        E::LABEL,
        roots,
        |term, children| {
            E::children(term, children);
            Ok(())
        },
        E::write_row,
    )
}

/// The table encoder for nodes whose children need outside context (an arena).
/// `children` pushes a node's children in declared order; `write_row` writes
/// its row without the child handles.
pub fn encode_rows<'term, T: 'term>(
    writer: &mut Writer,
    label: &'static str,
    roots: impl IntoIterator<Item = &'term T>,
    mut children: impl FnMut(&'term T, &mut ChildSink<'term, T>) -> Result<(), CodecError>,
    mut write_row: impl FnMut(&'term T, &mut Writer) -> Result<(), CodecError>,
) -> Result<(), CodecError> {
    // Patch the row count in place rather than buffering into a nested writer
    // and copying every encoded table twice. Stack-buffered stacks avoid heap
    // allocation for common small/medium term trees, spilling cleanly to Vec
    // for deep or wide trees.
    let count_offset = writer.reserve_u32();
    let mut count = 0_u32;
    let mut scratch = ChildSink::new();
    // Defer allocating and zeroing `SmallU32Stack` (128 B) and `SmallStepStack`
    // (768 B) until a root actually has children; most term tables are leaves.
    let mut stacks: Option<(SmallU32Stack, SmallStepStack<'term, T>)> = None;
    for root in roots {
        scratch.clear();
        children(root, &mut scratch)?;
        if scratch.is_empty() {
            write_row(root, writer)?;
            count = count
                .checked_add(1)
                .ok_or(CodecError::CollectionTooLong(label))?;
            continue;
        }
        let (completed, pending) =
            stacks.get_or_insert_with(|| (SmallU32Stack::new(), SmallStepStack::new()));
        let root_children =
            u32::try_from(scratch.len()).map_err(|_| CodecError::CollectionTooLong(label))?;
        pending.push(Step::Emit(root, root_children));
        scratch.for_each_rev(|child| pending.push(Step::Visit(child)));
        while let Some(step) = pending.pop() {
            match step {
                Step::Visit(term) => {
                    scratch.clear();
                    children(term, &mut scratch)?;
                    if scratch.is_empty() {
                        write_row(term, writer)?;
                        completed.push(count);
                        count = count
                            .checked_add(1)
                            .ok_or(CodecError::CollectionTooLong(label))?;
                    } else {
                        let term_children = u32::try_from(scratch.len())
                            .map_err(|_| CodecError::CollectionTooLong(label))?;
                        pending.push(Step::Emit(term, term_children));
                        scratch.for_each_rev(|child| pending.push(Step::Visit(child)));
                    }
                }
                Step::Emit(term, child_count) => {
                    write_row(term, writer)?;
                    completed.drain_tail_to(child_count as usize, writer);
                    if !pending.is_empty() {
                        completed.push(count);
                    }
                    count = count
                        .checked_add(1)
                        .ok_or(CodecError::CollectionTooLong(label))?;
                }
            }
        }
    }
    writer.patch_u32(count_offset, count);
    Ok(())
}

/// Estimates the number of nodes in a term tree up to `max_nodes`, returning a
/// scaled lower bound when the frontier hits the cap so callers can balance
/// parallel chunks and size output buffers without walking unbounded trees.
pub fn estimate_term_table_nodes<E: TermEncoding>(term: &E::Term, max_nodes: usize) -> usize {
    if E::is_leaf(term) || max_nodes <= 1 {
        return 1;
    }
    let mut scratch = ChildSink::new();
    E::children(term, &mut scratch);
    if scratch.is_empty() {
        return 1;
    }
    let mut stack: Vec<&E::Term> = Vec::with_capacity(32);
    scratch.for_each_rev(|child| stack.push(child));
    let mut visited = 1usize;
    while let Some(node) = stack.pop() {
        visited += 1;
        if visited >= max_nodes {
            return visited.saturating_add(stack.len().saturating_mul(2));
        }
        scratch.clear();
        E::children(node, &mut scratch);
        if !scratch.is_empty() {
            scratch.for_each_rev(|child| stack.push(child));
        }
    }
    visited
}

/// Encodes one term as a table with exactly one root.
#[inline]
pub fn encode_term_table<E: TermEncoding>(
    writer: &mut Writer,
    term: &E::Term,
) -> Result<(), CodecError> {
    if E::is_leaf(term) {
        writer.u32(1);
        return E::write_row(term, writer);
    }
    encode_term_forest::<E>(writer, std::iter::once(term))
}

/// Decodes a table into its roots, in order.
#[cfg(test)]
fn decode_term_forest<E: TermEncoding>(
    reader: &mut Reader<'_>,
) -> Result<Vec<E::Term>, CodecError> {
    decode_rows(reader, E::LABEL, 1, E::read_row)
}

/// The table decoder for rows that need outside context. Each row occupies at
/// least `minimum_row_bytes`; `read_row` takes the row's children with one
/// `TableChildren::take` call.
pub fn decode_rows<T>(
    reader: &mut Reader<'_>,
    label: &'static str,
    minimum_row_bytes: usize,
    mut read_row: impl FnMut(&mut Reader<'_>, &mut TableChildren<'_, T>) -> Result<T, CodecError>,
) -> Result<Vec<T>, CodecError> {
    let count = bounded_count(reader, minimum_row_bytes)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let mut pending_rows = SmallU32Stack::new();
    let mut pending_terms: Vec<T> = Vec::with_capacity(count.min(32));
    for row in 0..count {
        let row = u32::try_from(row).map_err(|_| CodecError::CollectionTooLong(label))?;
        let mut children = TableChildren {
            pending_rows: &mut pending_rows,
            pending_terms: &mut pending_terms,
            row,
            label,
        };
        let term = read_row(reader, &mut children)?;
        pending_rows.push(row);
        pending_terms.push(term);
    }
    Ok(pending_terms)
}

/// Decodes a table that must hold exactly one root.
pub fn decode_term_table<E: TermEncoding>(reader: &mut Reader<'_>) -> Result<E::Term, CodecError> {
    let count = bounded_count(reader, 1)?;
    if count == 0 {
        return Err(CodecError::NonCanonicalTermTable(E::LABEL));
    }
    if count == 1 {
        let mut pending_rows = SmallU32Stack::new();
        let mut pending_terms: Vec<E::Term> = Vec::new();
        let mut children = TableChildren {
            pending_rows: &mut pending_rows,
            pending_terms: &mut pending_terms,
            row: 0,
            label: E::LABEL,
        };
        return E::read_row(reader, &mut children);
    }
    let mut pending_rows = SmallU32Stack::new();
    let mut pending_terms: Vec<E::Term> = Vec::with_capacity(count.min(32));
    for row in 0..count {
        let row = u32::try_from(row).map_err(|_| CodecError::CollectionTooLong(E::LABEL))?;
        let mut children = TableChildren {
            pending_rows: &mut pending_rows,
            pending_terms: &mut pending_terms,
            row,
            label: E::LABEL,
        };
        let term = E::read_row(reader, &mut children)?;
        pending_rows.push(row);
        pending_terms.push(term);
    }
    match (pending_terms.pop(), pending_terms.is_empty()) {
        (Some(root), true) => Ok(root),
        _ => Err(CodecError::NonCanonicalTermTable(E::LABEL)),
    }
}

#[cfg(test)]
mod tests {
    use semantic_vocabulary::{ScalarTerm, ScalarType, ValueId};

    use super::*;
    use crate::terms::scalar::{decode_scalar_term, encode_scalar_term};

    /// Box trees drop recursively, so a deep test term is taken apart with an
    /// explicit stack before it is dropped.
    fn dismantle(term: ScalarTerm) {
        let mut pending = vec![term];
        while let Some(mut term) = pending.pop() {
            for operand in term.operands_mut() {
                pending.push(std::mem::replace(operand, ScalarTerm::boolean(false)));
            }
        }
    }

    fn negations(depth: usize) -> ScalarTerm {
        let mut term = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Boolean);
        for _ in 0..depth {
            term = ScalarTerm::boolean_not(term).unwrap();
        }
        term
    }

    fn encoded(term: &ScalarTerm) -> Vec<u8> {
        let mut writer = Writer::default();
        encode_scalar_term(&mut writer, term).unwrap();
        writer.finish()
    }

    #[test]
    fn a_hundred_thousand_deep_term_round_trips_on_the_default_stack() {
        std::thread::spawn(|| {
            let term = negations(100_000);
            let bytes = encoded(&term);
            assert_eq!(&bytes[..4], &100_001_u32.to_le_bytes());
            let mut reader = Reader::new(&bytes);
            let decoded = decode_scalar_term(&mut reader).unwrap();
            assert_eq!(reader.remaining(), 0);
            assert_eq!(encoded(&decoded), bytes);
            dismantle(decoded);
            dismantle(term);
        })
        .join()
        .expect("term tables encode and decode with an explicit stack");
    }

    #[test]
    fn rows_name_exactly_the_unconsumed_entries_before_them() {
        let bytes = encoded(&negations(2));
        // Rows: value (row 0), not -> 0 (row 1), not -> 1 (row 2).
        let second_handle = bytes.len() - 4;
        let first_handle = second_handle - 1 - 4;
        let refused = |offset: usize, handle: u32| {
            let mut changed = bytes.clone();
            changed[offset..offset + 4].copy_from_slice(&handle.to_le_bytes());
            decode_scalar_term(&mut Reader::new(&changed)).unwrap_err()
        };
        assert_eq!(
            refused(second_handle, 2),
            CodecError::TermTableForwardReference("scalar term")
        );
        assert_eq!(
            refused(second_handle, 7),
            CodecError::TermTableForwardReference("scalar term")
        );
        assert_eq!(
            refused(second_handle, 0),
            CodecError::NonCanonicalTermTable("scalar term")
        );
        assert_eq!(
            refused(first_handle, 1),
            CodecError::TermTableForwardReference("scalar term")
        );
        let mut two_roots = bytes.clone();
        two_roots.truncate(first_handle + 4);
        two_roots[..4].copy_from_slice(&2_u32.to_le_bytes());
        assert_eq!(
            decode_scalar_term(&mut Reader::new(&two_roots)).unwrap(),
            negations(1)
        );
        let mut leftover = encoded(&negations(1));
        leftover[..4].copy_from_slice(&3_u32.to_le_bytes());
        leftover.extend_from_slice(&bytes[4..4 + (first_handle - 1 - 4)]);
        assert_eq!(
            decode_scalar_term(&mut Reader::new(&leftover)).unwrap_err(),
            CodecError::NonCanonicalTermTable("scalar term")
        );
        let mut truncated = bytes.clone();
        truncated[..4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(
            decode_scalar_term(&mut Reader::new(&truncated)).unwrap_err(),
            CodecError::UnexpectedEnd
        );
    }

    #[test]
    fn leaf_and_multi_root_forests_encode_in_place_and_round_trip() {
        let leaf = ScalarTerm::boolean(true);
        let bytes = encoded(&leaf);
        assert_eq!(&bytes[..4], &1_u32.to_le_bytes());
        let mut reader = Reader::new(&bytes);
        assert_eq!(decode_scalar_term(&mut reader).unwrap(), leaf);
        assert_eq!(reader.remaining(), 0);

        struct Node {
            id: u8,
            children: Vec<Node>,
        }
        struct NodeTable;
        impl TermEncoding for NodeTable {
            type Term = Node;
            const LABEL: &'static str = "test node";
            fn children<'term>(term: &'term Node, out: &mut ChildSink<'term, Node>) {
                out.extend(term.children.iter());
            }
            fn write_row(term: &Node, writer: &mut Writer) -> Result<(), CodecError> {
                writer.u8(term.id);
                writer.u8(u8::try_from(term.children.len()).unwrap());
                Ok(())
            }
            fn read_row(
                reader: &mut Reader<'_>,
                children: &mut TableChildren<'_, Node>,
            ) -> Result<Node, CodecError> {
                let id = reader.u8()?;
                let count = usize::from(reader.u8()?);
                Ok(Node {
                    id,
                    children: children.take(reader, count)?,
                })
            }
        }
        let a = Node {
            id: 1,
            children: Vec::new(),
        };
        let b = Node {
            id: 2,
            children: vec![
                Node {
                    id: 3,
                    children: Vec::new(),
                },
                Node {
                    id: 4,
                    children: vec![Node {
                        id: 5,
                        children: Vec::new(),
                    }],
                },
            ],
        };
        let c = Node {
            id: 6,
            children: Vec::new(),
        };
        let mut writer = Writer::default();
        encode_term_forest::<NodeTable>(&mut writer, [&a, &b, &c]).unwrap();
        let forest_bytes = writer.finish();
        assert_eq!(&forest_bytes[..4], &6_u32.to_le_bytes());
        let mut forest_reader = Reader::new(&forest_bytes);
        let decoded = decode_term_forest::<NodeTable>(&mut forest_reader).unwrap();
        assert_eq!(forest_reader.remaining(), 0);
        assert_eq!(decoded.len(), 3);
        assert_eq!(decoded[0].id, 1);
        assert_eq!(decoded[1].id, 2);
        assert_eq!(decoded[1].children[0].id, 3);
        assert_eq!(decoded[1].children[1].id, 4);
        assert_eq!(decoded[1].children[1].children[0].id, 5);
        assert_eq!(decoded[2].id, 6);

        // Wide (>16 children) + deep (>32 depth) spill exercise.
        let mut wide_children = Vec::new();
        for i in 0..24u8 {
            let mut chain = Node {
                id: i.wrapping_add(100),
                children: Vec::new(),
            };
            if i == 23 {
                for d in 0..40u8 {
                    chain = Node {
                        id: d.wrapping_add(10),
                        children: vec![chain],
                    };
                }
            }
            wide_children.push(chain);
        }
        let wide_root = Node {
            id: 99,
            children: wide_children,
        };
        let mut spill_writer = Writer::default();
        encode_term_table::<NodeTable>(&mut spill_writer, &wide_root).unwrap();
        let spill_bytes = spill_writer.finish();
        let mut spill_reader = Reader::new(&spill_bytes);
        let spill_decoded = decode_term_table::<NodeTable>(&mut spill_reader).unwrap();
        assert_eq!(spill_reader.remaining(), 0);
        assert_eq!(spill_decoded.id, 99);
        assert_eq!(spill_decoded.children.len(), 24);
        assert_eq!(spill_decoded.children[0].id, 100);
        let mut cur = &spill_decoded.children[23];
        for d in (0..40u8).rev() {
            assert_eq!(cur.id, d.wrapping_add(10));
            assert_eq!(cur.children.len(), 1);
            cur = &cur.children[0];
        }
        assert_eq!(cur.id, 123);
        assert!(cur.children.is_empty());
    }
}
