// Target-neutral `dirty`-gated Structure-of-Arrays (SoA) unwind and line-map
// tables (Mark 3 M22 win: `wiki/drafts/designs/mark3/27_m22_diagnostics_unwind_parallel.md`).
//
// Each table stores entries in parallel flat `Vec` columns with zero hard caps
// and an explicit `dirty` gate:
// - When `!dirty`, `reset_dirty()` returns `0` immediately in O(1) without
//   touching any column vector.
// - When `dirty`, `reset_dirty()` clears every column while retaining heap
//   capacity so subsequent functions reuse the allocation up to its capacity.
// - `LineMapTable::record_from_byte_offsets` composes `diagnostics::LineCursor`
//   to convert sorted `(code_offset, source_byte_offset)` pairs into `(line,
//   column)` entries in O(N) total time.

use diagnostics::LineCursor;

/// Target-neutral unwind record for one framed machine/function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnwindEntry {
    pub code_start: u32,
    pub code_length: u32,
    pub prologue_length: u16,
    pub frame_bytes: u32,
    pub saved_register_mask: u32,
    pub flags: u8,
}

/// Target-neutral `dirty`-gated SoA unwind table (growable, zero hard caps).
#[derive(Debug, Clone)]
pub struct UnwindTable {
    code_starts: Vec<u32>,
    code_lengths: Vec<u32>,
    prologue_lengths: Vec<u16>,
    frame_bytes: Vec<u32>,
    saved_register_masks: Vec<u32>,
    flags: Vec<u8>,
    sort_order: Vec<usize>, // Reusable permutation scratch for in-place cycle sort; empty outside `ensure_sorted_by_code_start`.
    dirty: bool,            // True iff at least one entry was pushed since the last `reset_dirty`.
    sorted: bool, // True iff `code_starts` is non-decreasing; enables O(log N) binary search.
}

impl Default for UnwindTable {
    fn default() -> Self {
        Self::new()
    }
}

impl UnwindTable {
    #[inline]
    pub const fn new() -> Self {
        Self {
            code_starts: Vec::new(),
            code_lengths: Vec::new(),
            prologue_lengths: Vec::new(),
            frame_bytes: Vec::new(),
            saved_register_masks: Vec::new(),
            flags: Vec::new(),
            sort_order: Vec::new(),
            dirty: false,
            sorted: true,
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            code_starts: Vec::with_capacity(capacity),
            code_lengths: Vec::with_capacity(capacity),
            prologue_lengths: Vec::with_capacity(capacity),
            frame_bytes: Vec::with_capacity(capacity),
            saved_register_masks: Vec::with_capacity(capacity),
            flags: Vec::with_capacity(capacity),
            sort_order: Vec::new(),
            dirty: false,
            sorted: true,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.code_starts.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.code_starts.is_empty()
    }

    #[inline]
    pub const fn is_dirty(&self) -> bool {
        self.dirty
    }

    #[inline]
    pub const fn is_sorted(&self) -> bool {
        self.sorted
    }

    #[inline]
    pub fn push(&mut self, entry: UnwindEntry) {
        if let Some(&previous_start) = self.code_starts.last()
            && entry.code_start < previous_start
        {
            self.sorted = false;
        }
        self.code_starts.push(entry.code_start);
        self.code_lengths.push(entry.code_length);
        self.prologue_lengths.push(entry.prologue_length);
        self.frame_bytes.push(entry.frame_bytes);
        self.saved_register_masks.push(entry.saved_register_mask);
        self.flags.push(entry.flags);
        self.dirty = true;
    }

    #[inline]
    pub fn get(&self, index: usize) -> Option<UnwindEntry> {
        Some(UnwindEntry {
            code_start: *self.code_starts.get(index)?,
            code_length: self.code_lengths[index],
            prologue_length: self.prologue_lengths[index],
            frame_bytes: self.frame_bytes[index],
            saved_register_mask: self.saved_register_masks[index],
            flags: self.flags[index],
        })
    }

    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = UnwindEntry> + '_ {
        (0..self.len()).map(|index| UnwindEntry {
            code_start: self.code_starts[index],
            code_length: self.code_lengths[index],
            prologue_length: self.prologue_lengths[index],
            frame_bytes: self.frame_bytes[index],
            saved_register_mask: self.saved_register_masks[index],
            flags: self.flags[index],
        })
    }

    /// Replace the previous function's rows. A frameless function has no
    /// table to emit. The borrowed result expires before the next reset.
    pub fn record_function(&mut self, entries: &[UnwindEntry]) -> Option<&Self> {
        self.reset_dirty();
        for &entry in entries {
            self.push(entry);
        }
        if !self.is_dirty() {
            return None;
        }
        self.ensure_sorted_by_code_start();
        Some(self)
    }

    /// Sort entries by `code_start` in place if they were appended out of order.
    /// Permutes all six SoA columns in place via cycle decomposition so column
    /// backing allocations and capacities are preserved across `reset_dirty`.
    pub fn ensure_sorted_by_code_start(&mut self) {
        let code_start_count = self.code_starts.len();
        if self.sorted || code_start_count <= 1 {
            self.sorted = true;
            return;
        }
        self.sort_order.extend(0..code_start_count);
        self.sort_order
            .sort_unstable_by_key(|&index| self.code_starts[index]);
        // Permute all six columns in place via cycle decomposition, marking
        // visited positions with `usize::MAX` in `sort_order` so every column's
        // heap buffer and capacity survive across `reset_dirty`.
        for start in 0..code_start_count {
            let first_src = self.sort_order[start];
            if first_src == start || first_src == usize::MAX {
                continue;
            }
            let saved_start = self.code_starts[start];
            let saved_length = self.code_lengths[start];
            let saved_prologue = self.prologue_lengths[start];
            let saved_frame = self.frame_bytes[start];
            let saved_mask = self.saved_register_masks[start];
            let saved_flags = self.flags[start];
            let mut destination = start;
            loop {
                let source = self.sort_order[destination];
                self.sort_order[destination] = usize::MAX;
                if source == start {
                    self.code_starts[destination] = saved_start;
                    self.code_lengths[destination] = saved_length;
                    self.prologue_lengths[destination] = saved_prologue;
                    self.frame_bytes[destination] = saved_frame;
                    self.saved_register_masks[destination] = saved_mask;
                    self.flags[destination] = saved_flags;
                    break;
                }
                self.code_starts[destination] = self.code_starts[source];
                self.code_lengths[destination] = self.code_lengths[source];
                self.prologue_lengths[destination] = self.prologue_lengths[source];
                self.frame_bytes[destination] = self.frame_bytes[source];
                self.saved_register_masks[destination] = self.saved_register_masks[source];
                self.flags[destination] = self.flags[source];
                destination = source;
            }
        }
        self.sort_order.clear();
        self.sorted = true;
    }

    /// Look up the unwind entry covering `code_offset` in O(log N) when sorted.
    pub fn lookup_code_offset(&self, code_offset: u32) -> Option<UnwindEntry> {
        if self.is_empty() {
            return None;
        }
        if self.sorted {
            let position = self
                .code_starts
                .partition_point(|&start| start <= code_offset);
            let index = position.checked_sub(1)?;
            let start = self.code_starts[index];
            let length = self.code_lengths[index];
            if code_offset - start < length {
                self.get(index)
            } else {
                None
            }
        } else {
            self.iter().find(|entry| {
                code_offset >= entry.code_start
                    && code_offset - entry.code_start < entry.code_length
            })
        }
    }

    /// O(1) `dirty`-gated reset: returns `0` immediately when untouched, or clears
    /// all columns while preserving heap capacities and returns the cleared count.
    #[inline]
    pub fn reset_dirty(&mut self) -> usize {
        if !self.dirty {
            return 0;
        }
        let cleared = self.code_starts.len();
        self.code_starts.clear();
        self.code_lengths.clear();
        self.prologue_lengths.clear();
        self.frame_bytes.clear();
        self.saved_register_masks.clear();
        self.flags.clear();
        self.dirty = false;
        self.sorted = true;
        cleared
    }
}

/// Target-neutral code-offset to source-line mapping entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LineMapEntry {
    pub code_offset: u32,
    pub source_id: u32,
    pub line: u32,
    pub column: u16,
    pub flags: u8,
}

/// Target-neutral `dirty`-gated SoA line-map table (growable, zero hard caps).
#[derive(Debug, Clone)]
pub struct LineMapTable {
    code_offsets: Vec<u32>,
    source_ids: Vec<u32>,
    lines: Vec<u32>,
    columns: Vec<u16>,
    flags: Vec<u8>,
    dirty: bool,  // True iff at least one entry was pushed since the last `reset_dirty`.
    sorted: bool, // True iff `code_offsets` is non-decreasing; enables O(log N) binary search.
}

impl Default for LineMapTable {
    fn default() -> Self {
        Self::new()
    }
}

impl LineMapTable {
    #[inline]
    pub const fn new() -> Self {
        Self {
            code_offsets: Vec::new(),
            source_ids: Vec::new(),
            lines: Vec::new(),
            columns: Vec::new(),
            flags: Vec::new(),
            dirty: false,
            sorted: true,
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            code_offsets: Vec::with_capacity(capacity),
            source_ids: Vec::with_capacity(capacity),
            lines: Vec::with_capacity(capacity),
            columns: Vec::with_capacity(capacity),
            flags: Vec::with_capacity(capacity),
            dirty: false,
            sorted: true,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.code_offsets.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.code_offsets.is_empty()
    }

    #[inline]
    pub const fn is_dirty(&self) -> bool {
        self.dirty
    }

    #[inline]
    pub const fn is_sorted(&self) -> bool {
        self.sorted
    }

    #[inline]
    pub fn push(&mut self, entry: LineMapEntry) {
        if let Some(&previous_offset) = self.code_offsets.last()
            && entry.code_offset < previous_offset
        {
            self.sorted = false;
        }
        self.code_offsets.push(entry.code_offset);
        self.source_ids.push(entry.source_id);
        self.lines.push(entry.line);
        self.columns.push(entry.column);
        self.flags.push(entry.flags);
        self.dirty = true;
    }

    /// Push `entry` only if its `(source_id, line, column, flags)` differs from
    /// the last recorded entry (collapsing consecutive instructions on the same
    /// source location).
    #[inline]
    pub fn push_dedup(&mut self, entry: LineMapEntry) -> bool {
        if let Some(last_index) = self.code_offsets.len().checked_sub(1)
            && self.source_ids[last_index] == entry.source_id
            && self.lines[last_index] == entry.line
            && self.columns[last_index] == entry.column
            && self.flags[last_index] == entry.flags
        {
            return false;
        }
        self.push(entry);
        true
    }

    /// Convert `(code_offset, source_byte_offset)` pairs into `LineMapEntry`
    /// records using an O(N) incremental [`LineCursor`] over `source`.
    pub fn record_from_byte_offsets(
        &mut self,
        source_id: u32,
        source: &str,
        code_and_byte_offsets: &[(u32, usize)],
    ) {
        self.record_with_cursor(
            source_id,
            &mut LineCursor::new(source),
            code_and_byte_offsets,
        );
    }

    /// Start a fresh function without deduplicating against its predecessor.
    /// Keep one cursor per source across functions in source order.
    pub fn record_function(
        &mut self,
        source_id: u32,
        cursor: &mut LineCursor<'_>,
        code_and_byte_offsets: &[(u32, usize)],
    ) -> Option<&Self> {
        self.reset_dirty();
        self.record_with_cursor(source_id, cursor, code_and_byte_offsets);
        self.is_dirty().then_some(self)
    }

    fn record_with_cursor(
        &mut self,
        source_id: u32,
        cursor: &mut LineCursor<'_>,
        code_and_byte_offsets: &[(u32, usize)],
    ) {
        for &(code_offset, byte_offset) in code_and_byte_offsets {
            let line_column = cursor.advance_to(byte_offset);
            let column = u16::try_from(line_column.column).unwrap_or(u16::MAX);
            self.push_dedup(LineMapEntry {
                code_offset,
                source_id,
                line: line_column.line,
                column,
                flags: 0,
            });
        }
    }

    #[inline]
    pub fn get(&self, index: usize) -> Option<LineMapEntry> {
        Some(LineMapEntry {
            code_offset: *self.code_offsets.get(index)?,
            source_id: self.source_ids[index],
            line: self.lines[index],
            column: self.columns[index],
            flags: self.flags[index],
        })
    }

    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = LineMapEntry> + '_ {
        (0..self.len()).map(|index| LineMapEntry {
            code_offset: self.code_offsets[index],
            source_id: self.source_ids[index],
            line: self.lines[index],
            column: self.columns[index],
            flags: self.flags[index],
        })
    }

    /// Look up the latest entry with `entry.code_offset <= code_offset` in O(log N)
    /// when sorted.
    pub fn lookup_code_offset(&self, code_offset: u32) -> Option<LineMapEntry> {
        if self.is_empty() {
            return None;
        }
        if self.sorted {
            let position = self
                .code_offsets
                .partition_point(|&offset| offset <= code_offset);
            let index = position.checked_sub(1)?;
            self.get(index)
        } else {
            self.iter()
                .filter(|entry| entry.code_offset <= code_offset)
                .max_by_key(|entry| entry.code_offset)
        }
    }

    /// O(1) `dirty`-gated reset: returns `0` immediately when untouched, or clears
    /// all columns while preserving heap capacities and returns the cleared count.
    #[inline]
    pub fn reset_dirty(&mut self) -> usize {
        if !self.dirty {
            return 0;
        }
        let cleared = self.code_offsets.len();
        self.code_offsets.clear();
        self.source_ids.clear();
        self.lines.clear();
        self.columns.clear();
        self.flags.clear();
        self.dirty = false;
        self.sorted = true;
        cleared
    }
}

#[cfg(test)]
mod tests {
    use super::{LineMapEntry, LineMapTable, UnwindEntry, UnwindTable};

    #[test]
    fn function_emission_skips_clean_tables_and_reuses_storage_and_source_progress() {
        let mut unwind = UnwindTable::default();
        let mut lines = LineMapTable::default();
        let mut cursor = diagnostics::LineCursor::new("a\r\nb\nc");
        assert!(unwind.is_sorted() && lines.is_sorted());
        let entry = UnwindEntry {
            code_start: 16,
            code_length: 8,
            prologue_length: 4,
            frame_bytes: 32,
            saved_register_mask: 1,
            flags: 0,
        };
        let earlier = UnwindEntry {
            code_start: 0,
            ..entry
        };
        let rows = unwind.record_function(&[entry, earlier]).unwrap();
        assert_eq!(rows.get(0), Some(earlier));
        let starts = unwind.code_starts.as_ptr();
        let rows = lines
            .record_function(7, &mut cursor, &[(8, 0), (4, 3)])
            .unwrap();
        assert!(!rows.is_sorted());
        let offsets = lines.code_offsets.as_ptr();

        let rows = lines
            .record_function(7, &mut cursor, &[(0, 3), (4, 5)])
            .unwrap();
        assert!(rows.is_sorted());
        assert_eq!(rows.get(0).unwrap().line, 2);
        assert_eq!(rows.get(1).unwrap().line, 3);
        assert_eq!(cursor.current_byte_offset(), 5);
        for _ in 0..2 {
            assert!(unwind.record_function(&[]).is_none());
            assert!(lines.record_function(7, &mut cursor, &[]).is_none());
            assert!(unwind.lookup_code_offset(16).is_none());
            assert!(lines.lookup_code_offset(0).is_none());
        }
        assert_eq!(cursor.current_byte_offset(), 5);
        assert_eq!(unwind.record_function(&[entry]).unwrap().len(), 1);
        let rows = lines.record_function(7, &mut cursor, &[(0, 0)]).unwrap();
        assert_eq!(rows.get(0).unwrap().line, 1);
        assert_eq!(unwind.code_starts.as_ptr(), starts);
        assert_eq!(lines.code_offsets.as_ptr(), offsets);
    }

    #[test]
    fn unwind_table_tracks_dirty_sorts_and_looks_up_ranges() {
        let mut table = UnwindTable::new();
        assert!(!table.is_dirty());
        assert_eq!(table.reset_dirty(), 0);

        // Insert out-of-order entries, verify sorting and lookup.
        table.push(UnwindEntry {
            code_start: 0x200,
            code_length: 0x40,
            prologue_length: 12,
            frame_bytes: 64,
            saved_register_mask: 0x1008,
            flags: 1,
        });
        table.push(UnwindEntry {
            code_start: 0x100,
            code_length: 0x30,
            prologue_length: 8,
            frame_bytes: 32,
            saved_register_mask: 0x0008,
            flags: 0,
        });
        assert!(table.is_dirty());
        assert!(!table.is_sorted());
        table.ensure_sorted_by_code_start();
        assert!(table.is_sorted());
        assert_eq!(table.lookup_code_offset(0x110).unwrap().frame_bytes, 32);
        assert_eq!(table.lookup_code_offset(0x220).unwrap().frame_bytes, 64);
        assert!(table.lookup_code_offset(0x130).is_none());

        assert_eq!(table.reset_dirty(), 2);
        assert!(!table.is_dirty());
        assert!(table.is_empty());
        assert_eq!(table.reset_dirty(), 0);
    }

    #[test]
    fn line_map_table_records_via_line_cursor_dedups_and_resets_dirty() {
        let source = "fn main()\r\n{\n    let a = 1;\n    let b = 2;\n}\n";
        let mut table = LineMapTable::new();
        assert!(!table.is_dirty());
        assert_eq!(table.reset_dirty(), 0);

        table.record_from_byte_offsets(7, source, &[(0, 0), (4, 17), (8, 17), (12, 32)]);
        assert!(table.is_dirty());
        // Duplicate (line 3, col 5) at code_offset 8 was collapsed.
        assert_eq!(table.len(), 3);
        assert_eq!(
            table.lookup_code_offset(0),
            Some(LineMapEntry {
                code_offset: 0,
                source_id: 7,
                line: 1,
                column: 1,
                flags: 0,
            })
        );
        assert_eq!(table.lookup_code_offset(10).unwrap().line, 3);
        assert_eq!(table.lookup_code_offset(12).unwrap().line, 4);

        assert_eq!(table.reset_dirty(), 3);
        assert!(!table.is_dirty());
        assert!(table.is_empty());
        assert_eq!(table.reset_dirty(), 0);
    }

    #[test]
    fn unwind_table_inplace_sort_handles_multi_cycles_and_preserves_column_buffers() {
        let mut table = UnwindTable::with_capacity(8);
        // 6 entries forming a fixed point (index 0), a 3-cycle (indices 1, 2, 3),
        // and a 2-cycle (indices 4, 5) once sorted by code_start.
        let entries = [
            UnwindEntry {
                code_start: 0x100,
                code_length: 0x10,
                prologue_length: 4,
                frame_bytes: 16,
                saved_register_mask: 0x01,
                flags: 1,
            },
            UnwindEntry {
                code_start: 0x400,
                code_length: 0x40,
                prologue_length: 16,
                frame_bytes: 64,
                saved_register_mask: 0x04,
                flags: 4,
            },
            UnwindEntry {
                code_start: 0x200,
                code_length: 0x20,
                prologue_length: 8,
                frame_bytes: 32,
                saved_register_mask: 0x02,
                flags: 2,
            },
            UnwindEntry {
                code_start: 0x300,
                code_length: 0x30,
                prologue_length: 12,
                frame_bytes: 48,
                saved_register_mask: 0x03,
                flags: 3,
            },
            UnwindEntry {
                code_start: 0x600,
                code_length: 0x60,
                prologue_length: 24,
                frame_bytes: 96,
                saved_register_mask: 0x06,
                flags: 6,
            },
            UnwindEntry {
                code_start: 0x500,
                code_length: 0x50,
                prologue_length: 20,
                frame_bytes: 80,
                saved_register_mask: 0x05,
                flags: 5,
            },
        ];
        for entry in entries {
            table.push(entry);
        }

        let before_ptrs = (
            table.code_starts.as_ptr(),
            table.code_lengths.as_ptr(),
            table.prologue_lengths.as_ptr(),
            table.frame_bytes.as_ptr(),
            table.saved_register_masks.as_ptr(),
            table.flags.as_ptr(),
        );
        let before_caps = (
            table.code_starts.capacity(),
            table.code_lengths.capacity(),
            table.prologue_lengths.capacity(),
            table.frame_bytes.capacity(),
            table.saved_register_masks.capacity(),
            table.flags.capacity(),
        );

        table.ensure_sorted_by_code_start();
        assert!(table.is_sorted());
        assert_eq!(
            (
                table.code_starts.as_ptr(),
                table.code_lengths.as_ptr(),
                table.prologue_lengths.as_ptr(),
                table.frame_bytes.as_ptr(),
                table.saved_register_masks.as_ptr(),
                table.flags.as_ptr(),
            ),
            before_ptrs
        );
        assert_eq!(
            (
                table.code_starts.capacity(),
                table.code_lengths.capacity(),
                table.prologue_lengths.capacity(),
                table.frame_bytes.capacity(),
                table.saved_register_masks.capacity(),
                table.flags.capacity(),
            ),
            before_caps
        );

        let sorted: Vec<UnwindEntry> = table.iter().collect();
        let expected_starts = [0x100, 0x200, 0x300, 0x400, 0x500, 0x600];
        for (index, &expected_start) in expected_starts.iter().enumerate() {
            let entry = sorted[index];
            let rank = (index + 1) as u32;
            assert_eq!(entry.code_start, expected_start);
            assert_eq!(entry.code_length, rank * 0x10);
            assert_eq!(entry.prologue_length, (rank * 4) as u16);
            assert_eq!(entry.frame_bytes, rank * 16);
            assert_eq!(entry.saved_register_mask, rank);
            assert_eq!(entry.flags, rank as u8);
        }

        let sort_order_pointer = table.sort_order.as_ptr();
        let sort_order_cap = table.sort_order.capacity();
        assert_eq!(table.reset_dirty(), 6);
        assert!(table.sort_order.is_empty());

        // Second unsorted batch within existing capacity must reuse both columns and sort_order.
        table.push(entries[4]);
        table.push(entries[2]);
        table.ensure_sorted_by_code_start();
        assert_eq!(table.code_starts.as_ptr(), before_ptrs.0);
        assert_eq!(table.sort_order.as_ptr(), sort_order_pointer);
        assert_eq!(table.sort_order.capacity(), sort_order_cap);
        assert_eq!(table.get(0).unwrap().code_start, 0x200);
        assert_eq!(table.get(1).unwrap().code_start, 0x600);
    }
}
