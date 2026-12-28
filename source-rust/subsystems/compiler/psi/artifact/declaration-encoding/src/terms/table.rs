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
    #[inline(always)]
    fn new() -> Self {
        Self {
            inline: [0; 8],
            len: 0,
            spill: Vec::new(),
        }
    }

    #[inline(always)]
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

    /// Optional fast path for common small non-leaf term shapes (such as 1-leaf
    /// unary and 2-leaf binary trees) that writes the complete postorder table
    /// directly without initializing traversal stacks.
    #[inline(always)]
    fn try_encode_small(_term: &Self::Term, _writer: &mut Writer) -> Result<bool, CodecError> {
        Ok(false)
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

#[cold]
#[inline(never)]
fn non_canonical_table<T>(label: &'static str) -> Result<T, CodecError> {
    Err(CodecError::NonCanonicalTermTable(label))
}

#[cold]
#[inline(never)]
fn handle_mismatch_error<T>(
    reader: &mut Reader<'_>,
    row: u32,
    label: &'static str,
) -> Result<T, CodecError> {
    let handle = reader.u32()?;
    Err(if handle >= row {
        CodecError::TermTableForwardReference(label)
    } else {
        CodecError::NonCanonicalTermTable(label)
    })
}

#[cold]
#[inline(never)]
fn handle_pair_mismatch_error<T>(
    reader: &mut Reader<'_>,
    row: u32,
    expected_first: u32,
    label: &'static str,
) -> Result<T, CodecError> {
    let first = reader.u32()?;
    if expected_first != first {
        return Err(if first >= row {
            CodecError::TermTableForwardReference(label)
        } else {
            CodecError::NonCanonicalTermTable(label)
        });
    }
    handle_mismatch_error(reader, row, label)
}

/// The completed entries a row may consume while it is decoded.
pub struct TableChildren<'stack, T> {
    pending_rows: Option<&'stack mut Vec<u32>>, // `None` only on the zero-scratch `count == 1` fast path.
    pending_terms: Option<&'stack mut Vec<T>>,  // Decoded subterms awaiting a parent row.
    row: u32, // Current row index; any handle `>= row` is a forward reference.
    label: &'static str,
}

impl<T> TableChildren<'_, T> {
    #[inline]
    pub fn empty(label: &'static str) -> Self {
        Self {
            pending_rows: None,
            pending_terms: None,
            row: 0,
            label,
        }
    }

    fn validate_handles(&self, reader: &mut Reader<'_>, count: usize) -> Result<usize, CodecError> {
        let pending_rows = self
            .pending_rows
            .as_deref()
            .ok_or(CodecError::NonCanonicalTermTable(self.label))?;
        let base = pending_rows.len().checked_sub(count);
        let row_slice = pending_rows.as_slice();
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
    #[inline(always)]
    pub fn take_one(&mut self, reader: &mut Reader<'_>) -> Result<T, CodecError> {
        let Some(pending_rows) = self.pending_rows.as_deref_mut() else {
            return non_canonical_table(self.label);
        };
        let len = pending_rows.len();
        if len == 0 {
            return non_canonical_table(self.label);
        }
        let base = len - 1;
        let expected = pending_rows[base];
        if let Some(chunk) = reader.peek_chunk::<4>()
            && u32::from_le_bytes(*chunk) == expected
        {
            reader.skip(4);
        } else {
            return handle_mismatch_error(reader, self.row, self.label);
        }
        pending_rows.truncate(base);
        match self.pending_terms.as_deref_mut().and_then(Vec::pop) {
            Some(term) => Ok(term),
            None => non_canonical_table(self.label),
        }
    }

    /// Reads two handles and pops the two completed children in order without allocating a `Vec`.
    #[inline(always)]
    pub fn take_two(&mut self, reader: &mut Reader<'_>) -> Result<(T, T), CodecError> {
        let Some(pending_rows) = self.pending_rows.as_deref_mut() else {
            return non_canonical_table(self.label);
        };
        let len = pending_rows.len();
        if len < 2 {
            return non_canonical_table(self.label);
        }
        let base = len - 2;
        let expected_first = pending_rows[base];
        let expected_second = pending_rows[base + 1];
        if let Some(chunk) = reader.peek_chunk::<8>()
            && u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]) == expected_first
            && u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]) == expected_second
        {
            reader.skip(8);
        } else {
            return handle_pair_mismatch_error(reader, self.row, expected_first, self.label);
        }
        pending_rows.truncate(base);
        let Some(pending_terms) = self.pending_terms.as_deref_mut() else {
            return non_canonical_table(self.label);
        };
        let (Some(right), Some(left)) = (pending_terms.pop(), pending_terms.pop()) else {
            return non_canonical_table(self.label);
        };
        Ok((left, right))
    }

    /// Reads `1 + rest_count` handles and splits out the leading entry without calling `split_off`.
    #[inline]
    pub fn take_one_and_rest(
        &mut self,
        reader: &mut Reader<'_>,
        rest_count: usize,
    ) -> Result<(T, Vec<T>), CodecError> {
        let total = rest_count
            .checked_add(1)
            .ok_or(CodecError::NonCanonicalTermTable(self.label))?;
        let base = self.validate_handles(reader, total)?;
        self.pending_rows
            .as_deref_mut()
            .ok_or(CodecError::NonCanonicalTermTable(self.label))?
            .truncate(base);
        let pending_terms = self
            .pending_terms
            .as_deref_mut()
            .ok_or(CodecError::NonCanonicalTermTable(self.label))?;
        if rest_count == 0 {
            let first = pending_terms
                .pop()
                .ok_or(CodecError::NonCanonicalTermTable(self.label))?;
            return Ok((first, Vec::new()));
        }
        let mut drained = pending_terms.drain(base..);
        let first = drained
            .next()
            .ok_or(CodecError::NonCanonicalTermTable(self.label))?;
        let mut rest = Vec::with_capacity(rest_count);
        rest.extend(drained);
        Ok((first, rest))
    }

    /// Reads `count` handles and returns the entries they name, in order.
    pub fn take(&mut self, reader: &mut Reader<'_>, count: usize) -> Result<Vec<T>, CodecError> {
        if count == 0 {
            return Ok(Vec::new());
        }
        let base = self.validate_handles(reader, count)?;
        self.pending_rows
            .as_deref_mut()
            .ok_or(CodecError::NonCanonicalTermTable(self.label))?
            .truncate(base);
        let pending_terms = self
            .pending_terms
            .as_deref_mut()
            .ok_or(CodecError::NonCanonicalTermTable(self.label))?;
        Ok(pending_terms.drain(base..).collect())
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
    if E::try_encode_small(term, writer)? {
        return Ok(());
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
    let mut pending_rows: Vec<u32> = Vec::with_capacity(count.min(32));
    let mut pending_terms: Vec<T> = Vec::with_capacity(count.min(32));
    for row in 0..count {
        let row = u32::try_from(row).map_err(|_| CodecError::CollectionTooLong(label))?;
        let mut children = TableChildren {
            pending_rows: Some(&mut pending_rows),
            pending_terms: Some(&mut pending_terms),
            row,
            label,
        };
        let term = read_row(reader, &mut children)?;
        pending_rows.push(row);
        pending_terms.push(term);
    }
    Ok(pending_terms)
}

/// Reusable decode buffers across sequential postorder term tables (such as
/// propositions and proof-evidence trees inside an evidence bundle).
pub struct TermTableScratch<T> {
    pending_rows: Vec<u32>,
    pending_terms: Vec<T>,
}

impl<T> Default for TermTableScratch<T> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T> TermTableScratch<T> {
    #[inline]
    pub fn new() -> Self {
        Self {
            pending_rows: Vec::new(),
            pending_terms: Vec::new(),
        }
    }

    #[inline(always)]
    pub fn clear(&mut self) {
        self.pending_rows.clear();
        self.pending_terms.clear();
    }

    /// Decodes remaining postorder rows reusing `self`'s buffers after one or two
    /// leading leaf nodes have already been decoded.
    #[inline]
    pub fn finish_rows_from(
        &mut self,
        label: &'static str,
        total_rows: u32,
        mut read_row: impl FnMut(&mut Reader<'_>, &mut TableChildren<'_, T>) -> Result<T, CodecError>,
        reader: &mut Reader<'_>,
        first: T,
        second: Option<T>,
    ) -> Result<T, CodecError> {
        self.clear();
        self.pending_rows.push(0);
        self.pending_terms.push(first);
        let mut next_row = 1_u32;
        if let Some(second) = second {
            self.pending_rows.push(1);
            self.pending_terms.push(second);
            next_row = 2;
        }
        for row in next_row..total_rows {
            let mut children = TableChildren {
                pending_rows: Some(&mut self.pending_rows),
                pending_terms: Some(&mut self.pending_terms),
                row,
                label,
            };
            let term = read_row(reader, &mut children)?;
            self.pending_rows.push(row);
            self.pending_terms.push(term);
        }
        if self.pending_terms.len() != 1 {
            return Err(CodecError::NonCanonicalTermTable(label));
        }
        self.pending_terms
            .pop()
            .ok_or(CodecError::NonCanonicalTermTable(label))
    }
}

/// Decodes a table that must hold exactly one root using caller-owned reusable scratch.
pub fn decode_term_table_in<E: TermEncoding>(
    reader: &mut Reader<'_>,
    scratch: &mut TermTableScratch<E::Term>,
) -> Result<E::Term, CodecError> {
    let count = bounded_count(reader, 1)?;
    if count == 0 {
        return Err(CodecError::NonCanonicalTermTable(E::LABEL));
    }
    if count == 1 {
        let mut children = TableChildren {
            pending_rows: None,
            pending_terms: None,
            row: 0,
            label: E::LABEL,
        };
        return E::read_row(reader, &mut children);
    }
    decode_term_table_in_with_count::<E>(reader, count, scratch)
}

/// Decodes a multi-row table whose row count has already been read and checked (`count > 1`).
#[inline]
pub fn decode_term_table_in_with_count<E: TermEncoding>(
    reader: &mut Reader<'_>,
    count: usize,
    scratch: &mut TermTableScratch<E::Term>,
) -> Result<E::Term, CodecError> {
    let count_u32 = u32::try_from(count).map_err(|_| CodecError::CollectionTooLong(E::LABEL))?;
    scratch.clear();
    let extra = count.min(256);
    if scratch.pending_terms.capacity() < extra {
        scratch.pending_terms.reserve(extra);
    }
    if scratch.pending_rows.capacity() < extra {
        scratch.pending_rows.reserve(extra);
    }
    for row in 0..count_u32 {
        let mut children = TableChildren {
            pending_rows: Some(&mut scratch.pending_rows),
            pending_terms: Some(&mut scratch.pending_terms),
            row,
            label: E::LABEL,
        };
        let term = E::read_row(reader, &mut children)?;
        scratch.pending_rows.push(row);
        scratch.pending_terms.push(term);
    }
    match (
        scratch.pending_terms.pop(),
        scratch.pending_terms.is_empty(),
    ) {
        (Some(root), true) => Ok(root),
        _ => Err(CodecError::NonCanonicalTermTable(E::LABEL)),
    }
}

/// Decodes a table that must hold exactly one root using reusable caller-owned scratch
/// and a row reader that carries external scratch context.
pub fn decode_term_table_with_scratch<T>(
    reader: &mut Reader<'_>,
    label: &'static str,
    scratch: &mut TermTableScratch<T>,
    mut read_row: impl FnMut(&mut Reader<'_>, &mut TableChildren<'_, T>) -> Result<T, CodecError>,
) -> Result<T, CodecError> {
    let count = bounded_count(reader, 1)?;
    if count == 0 {
        return Err(CodecError::NonCanonicalTermTable(label));
    }
    if count == 1 {
        let mut children = TableChildren {
            pending_rows: None,
            pending_terms: None,
            row: 0,
            label,
        };
        return read_row(reader, &mut children);
    }
    decode_term_table_with_count_and_scratch(reader, count, label, scratch, read_row)
}

/// Decodes a multi-row table whose row count has already been read and checked (`count > 1`).
#[inline]
pub fn decode_term_table_with_count_and_scratch<T>(
    reader: &mut Reader<'_>,
    count: usize,
    label: &'static str,
    scratch: &mut TermTableScratch<T>,
    mut read_row: impl FnMut(&mut Reader<'_>, &mut TableChildren<'_, T>) -> Result<T, CodecError>,
) -> Result<T, CodecError> {
    let count_u32 = u32::try_from(count).map_err(|_| CodecError::CollectionTooLong(label))?;
    scratch.clear();
    let extra = count.min(256);
    if scratch.pending_terms.capacity() < extra {
        scratch.pending_terms.reserve(extra);
    }
    if scratch.pending_rows.capacity() < extra {
        scratch.pending_rows.reserve(extra);
    }
    for row in 0..count_u32 {
        let mut children = TableChildren {
            pending_rows: Some(&mut scratch.pending_rows),
            pending_terms: Some(&mut scratch.pending_terms),
            row,
            label,
        };
        let term = read_row(reader, &mut children)?;
        scratch.pending_rows.push(row);
        scratch.pending_terms.push(term);
    }
    match (
        scratch.pending_terms.pop(),
        scratch.pending_terms.is_empty(),
    ) {
        (Some(root), true) => Ok(root),
        _ => Err(CodecError::NonCanonicalTermTable(label)),
    }
}

/// Decodes a table whose interior nodes are shared via `Arc<T>`, returning the root
/// directly without wrapping or copying it into the stack.
#[inline]
pub fn decode_term_table_arc_with_scratch<T>(
    reader: &mut Reader<'_>,
    label: &'static str,
    scratch: &mut TermTableScratch<std::sync::Arc<T>>,
    mut read_row: impl FnMut(
        &mut Reader<'_>,
        &mut TableChildren<'_, std::sync::Arc<T>>,
    ) -> Result<T, CodecError>,
) -> Result<T, CodecError> {
    decode_term_table_arc_with_root_flag_and_scratch(
        reader,
        label,
        scratch,
        |reader, children, _is_root| read_row(reader, children),
    )
}

/// Like [`decode_term_table_arc_with_scratch`], also telling `read_row` whether
/// the current postorder entry is the final root row.
#[inline]
pub fn decode_term_table_arc_with_root_flag_and_scratch<T>(
    reader: &mut Reader<'_>,
    label: &'static str,
    scratch: &mut TermTableScratch<std::sync::Arc<T>>,
    mut read_row: impl FnMut(
        &mut Reader<'_>,
        &mut TableChildren<'_, std::sync::Arc<T>>,
        bool,
    ) -> Result<T, CodecError>,
) -> Result<T, CodecError> {
    let count = bounded_count(reader, 1)?;
    if count == 0 {
        return Err(CodecError::NonCanonicalTermTable(label));
    }
    if count == 1 {
        let mut children = TableChildren {
            pending_rows: None,
            pending_terms: None,
            row: 0,
            label,
        };
        return read_row(reader, &mut children, true);
    }
    let count_u32 = u32::try_from(count).map_err(|_| CodecError::CollectionTooLong(label))?;
    scratch.clear();
    let extra = count.min(256);
    if scratch.pending_terms.capacity() < extra {
        scratch.pending_terms.reserve(extra);
    }
    if scratch.pending_rows.capacity() < extra {
        scratch.pending_rows.reserve(extra);
    }
    for row_id in 0..count_u32 {
        let is_root = row_id + 1 == count_u32;
        let mut children = TableChildren {
            pending_rows: Some(&mut scratch.pending_rows),
            pending_terms: Some(&mut scratch.pending_terms),
            row: row_id,
            label,
        };
        let term = read_row(reader, &mut children, is_root)?;
        if is_root {
            return if scratch.pending_terms.is_empty() {
                Ok(term)
            } else {
                Err(CodecError::NonCanonicalTermTable(label))
            };
        }
        scratch.pending_rows.push(row_id);
        scratch.pending_terms.push(std::sync::Arc::new(term));
    }
    Err(CodecError::NonCanonicalTermTable(label))
}

/// Decodes a table that must hold exactly one root.
pub fn decode_term_table<E: TermEncoding>(reader: &mut Reader<'_>) -> Result<E::Term, CodecError> {
    let count = bounded_count(reader, 1)?;
    if count == 0 {
        return Err(CodecError::NonCanonicalTermTable(E::LABEL));
    }
    if count == 1 {
        let mut children = TableChildren {
            pending_rows: None,
            pending_terms: None,
            row: 0,
            label: E::LABEL,
        };
        return E::read_row(reader, &mut children);
    }
    let mut scratch = TermTableScratch::new();
    let extra = count.min(32);
    scratch.pending_terms.reserve(extra);
    for row in 0..count {
        let row = u32::try_from(row).map_err(|_| CodecError::CollectionTooLong(E::LABEL))?;
        let mut children = TableChildren {
            pending_rows: Some(&mut scratch.pending_rows),
            pending_terms: Some(&mut scratch.pending_terms),
            row,
            label: E::LABEL,
        };
        let term = E::read_row(reader, &mut children)?;
        scratch.pending_rows.push(row);
        scratch.pending_terms.push(term);
    }
    match (
        scratch.pending_terms.pop(),
        scratch.pending_terms.is_empty(),
    ) {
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
        let first_leaf = Node {
            id: 1,
            children: Vec::new(),
        };
        let nested_tree = Node {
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
        let last_leaf = Node {
            id: 6,
            children: Vec::new(),
        };
        let mut writer = Writer::default();
        encode_term_forest::<NodeTable>(&mut writer, [&first_leaf, &nested_tree, &last_leaf])
            .unwrap();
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
        for child_index in 0..24u8 {
            let mut chain = Node {
                id: child_index.wrapping_add(100),
                children: Vec::new(),
            };
            if child_index == 23 {
                for depth in 0..40u8 {
                    chain = Node {
                        id: depth.wrapping_add(10),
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
        let mut current_node = &spill_decoded.children[23];
        for depth in (0..40u8).rev() {
            assert_eq!(current_node.id, depth.wrapping_add(10));
            assert_eq!(current_node.children.len(), 1);
            current_node = &current_node.children[0];
        }
        assert_eq!(current_node.id, 123);
        assert!(current_node.children.is_empty());
    }
}
