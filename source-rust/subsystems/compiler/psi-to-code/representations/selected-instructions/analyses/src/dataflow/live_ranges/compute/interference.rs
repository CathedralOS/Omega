//! Sweep half-open live fragments into sparse upper-triangular bitsets.
use super::{
    BlockPointDomain, LiveRangeFragment, LiveRangePoint, RegisterOperandAccess, SelectedBlockId,
    VirtualFixedConstraint, VirtualFixedConstraintSite, VirtualInterference, VirtualInterferences,
    VirtualLiveRange, VirtualOccurrence,
};
use selected_instructions::{
    EdgeRegisterTransfer, SelectedCasePayloadTransport, SelectedFunction, SelectedInstructionKind,
    SelectedValueTransport, VirtualRegisterId, terminator_successors,
};

#[derive(Clone, Copy)]
struct CopyRowState {
    parent: u32,
    root: u32,
    param_start: u32,
    param_end: u32,
    is_copy_source: bool,
}

pub(super) struct CopyEquivalenceInputs<'a> {
    pub(super) selected: &'a SelectedFunction,
    pub(super) virtual_rows: &'a [VirtualLiveRange],
    pub(super) virtual_occurrences: &'a [VirtualOccurrence],
    pub(super) virtual_fixed_constraints: &'a [VirtualFixedConstraint],
    pub(super) virtual_fragments: &'a [LiveRangeFragment],
    pub(super) block_domains: &'a [BlockPointDomain],
    pub(super) edge_transfers: &'a [EdgeRegisterTransfer],
}

#[derive(Clone, Copy)]
struct Word {
    row: u32,
    base: u32,
    bits: u64,
}

/// Borrowed graph for placement. Published plans already own runs, while
/// streaming keeps the sweep's words alive until verification or recovery.
#[derive(Clone, Copy)]
pub struct InterferenceView<'a> {
    rows: &'a [VirtualLiveRange],
    words: &'a [Word],
    published: Option<&'a VirtualInterferences>,
}

impl<'a> InterferenceView<'a> {
    pub fn published(pairs: &'a VirtualInterferences) -> Self {
        Self {
            rows: &[],
            words: &[],
            published: Some(pairs),
        }
    }

    pub fn pair_count(self) -> usize {
        if let Some(pairs) = self.published {
            return pairs.len();
        }
        self.words
            .iter()
            .map(|word| word.bits.count_ones() as usize)
            .sum()
    }

    pub fn runs(
        self,
    ) -> impl Iterator<
        Item = (
            VirtualRegisterId,
            impl Iterator<Item = VirtualRegisterId> + 'a,
        ),
    > + 'a {
        let rows = self.rows;
        let packed = self
            .words
            .chunk_by(|left, right| left.row == right.row)
            .map(move |run| (rows[run[0].row as usize].virtual_register, run, &[][..]));
        let stored = self
            .published
            .into_iter()
            .flat_map(|pairs| pairs.runs())
            .map(|(lower, ids)| (lower, &[][..], ids));
        packed.chain(stored).map(move |(lower, run, ids)| {
            let higher = run.iter().flat_map(move |word| {
                let mut bits = word.bits;
                std::iter::from_fn(move || {
                    if bits == 0 {
                        return None;
                    }
                    let row = word.base + bits.trailing_zeros();
                    bits &= bits - 1;
                    Some(rows[row as usize].virtual_register)
                })
            });
            (lower, higher.chain(ids.iter().copied()))
        })
    }

    pub fn iter(self) -> impl Iterator<Item = VirtualInterference> + 'a {
        self.runs()
            .flat_map(|(lower, ids)| ids.map(move |higher| VirtualInterference { lower, higher }))
    }

    pub fn contains(self, pair: VirtualInterference) -> bool {
        if let Some(pairs) = self.published {
            return pairs.binary_search(&pair).is_ok();
        }
        let row_of = |id: VirtualRegisterId| {
            let index = id.0 as usize;
            if self
                .rows
                .get(index)
                .is_some_and(|row| row.virtual_register == id)
            {
                Some(index)
            } else {
                self.rows
                    .binary_search_by_key(&id, |row| row.virtual_register)
                    .ok()
            }
        };
        let (Some(lower), Some(higher)) = (row_of(pair.lower), row_of(pair.higher)) else {
            return false;
        };
        let key = (lower as u32, higher as u32 & !63);
        self.words
            .binary_search_by_key(&key, |word| (word.row, word.base))
            .is_ok_and(|index| self.words[index].bits & (1 << (higher & 63)) != 0)
    }

    #[inline]
    pub fn rows(self) -> &'a [VirtualLiveRange] {
        self.rows
    }

    /// Visits packed `(row, base, bits)` upper-triangular interference words when
    /// this view borrows streamed scratch storage, returning `None` when backed
    /// by a published `VirtualInterferences` table.
    #[inline]
    pub fn try_for_each_word<E>(
        self,
        mut visit: impl FnMut(u32, u32, u64) -> Result<(), E>,
    ) -> Option<Result<(), E>> {
        if self.published.is_some() {
            return None;
        }
        for word in self.words {
            if let Err(error) = visit(word.row, word.base, word.bits) {
                return Some(Err(error));
            }
        }
        Some(Ok(()))
    }

    pub fn materialize(self) -> VirtualInterferences {
        if let Some(published) = self.published {
            return published.clone();
        }
        let mut pairs = VirtualInterferences::new();
        let mut row_highers = Vec::<VirtualRegisterId>::new();
        for run in self.words.chunk_by(|left, right| left.row == right.row) {
            let lower = self.rows[run[0].row as usize].virtual_register;
            row_highers.clear();
            for word in run {
                let mut bits = word.bits;
                while bits != 0 {
                    let row = word.base + bits.trailing_zeros();
                    bits &= bits - 1;
                    row_highers.push(self.rows[row as usize].virtual_register);
                }
            }
            pairs.extend_lower_run_from_slice(lower, &row_highers);
        }
        if !self
            .rows
            .windows(2)
            .all(|pair| pair[0].virtual_register < pair[1].virtual_register)
        {
            pairs.sort_unstable_and_dedup();
        }
        pairs
    }
}

pub(super) const DIRECT_INTERF_LIMIT: usize = 2048;
const DIRECT_INTERF_WORDS: usize = 32;
const DIRECT_RETAIN_WORDS: usize = 32_768;
const SWEEP_TILE_STRIPES: usize = 8;

pub(super) struct DirectInterferenceBuilder<'a> {
    adj: &'a mut [u64],
    tile_dirty: &'a mut [u32; DIRECT_INTERF_WORDS],
    width: usize,
    live_words: [u64; DIRECT_INTERF_WORDS],
    live_nonempty: u32,
    entry_words: [u64; DIRECT_INTERF_WORDS],
    entry_nonempty: u32,
    consistent: bool,
}

impl DirectInterferenceBuilder<'_> {
    #[inline]
    pub(super) fn set_live(&mut self, register_slot: usize) {
        let word_index = register_slot >> 6;
        self.live_words[word_index] |= 1u64 << (register_slot & 63);
        self.live_nonempty |= 1u32 << word_index;
    }

    #[inline]
    pub(super) fn clear_live(&mut self, register_slot: usize) {
        let word_index = register_slot >> 6;
        let updated = self.live_words[word_index] & !(1u64 << (register_slot & 63));
        self.live_words[word_index] = updated;
        if updated == 0 {
            self.live_nonempty &= !(1u32 << word_index);
        }
    }

    #[inline]
    pub(super) fn record_live_interference(&mut self, register_slot: usize) {
        let mut active = self.live_nonempty;
        if active == 0 {
            return;
        }
        self.tile_dirty[register_slot >> 6] |= active;
        let row_base = register_slot * self.width;
        while active != 0 {
            let word_index = active.trailing_zeros() as usize;
            active &= active - 1;
            self.adj[row_base + word_index] |= self.live_words[word_index];
        }
    }

    #[inline]
    pub(super) fn mark_entry(&mut self, register_slot: usize) {
        let word_index = register_slot >> 6;
        self.entry_words[word_index] |= 1u64 << (register_slot & 63);
        self.entry_nonempty |= 1u32 << word_index;
    }

    #[inline]
    pub(super) fn flush_block_entry(&mut self) {
        let entry_mask = self.entry_nonempty;
        if entry_mask != self.live_nonempty {
            self.consistent = false;
        } else {
            let mut check = entry_mask;
            while check != 0 {
                let word_index = check.trailing_zeros() as usize;
                check &= check - 1;
                if self.entry_words[word_index] != self.live_words[word_index] {
                    self.consistent = false;
                    break;
                }
            }
        }
        if entry_mask != 0 {
            let mut row_words = entry_mask;
            while row_words != 0 {
                let row_stripe = row_words.trailing_zeros() as usize;
                row_words &= row_words - 1;
                self.tile_dirty[row_stripe] |= entry_mask;
                let mut bits = self.entry_words[row_stripe];
                let base_register = row_stripe << 6;
                while bits != 0 {
                    let bit = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let row_base = (base_register + bit) * self.width;
                    let mut col_words = entry_mask;
                    while col_words != 0 {
                        let col_index = col_words.trailing_zeros() as usize;
                        col_words &= col_words - 1;
                        self.adj[row_base + col_index] |= self.entry_words[col_index];
                    }
                }
                self.entry_words[row_stripe] = 0;
            }
            self.entry_nonempty = 0;
        }
        let mut live_mask = self.live_nonempty;
        while live_mask != 0 {
            let word_index = live_mask.trailing_zeros() as usize;
            live_mask &= live_mask - 1;
            self.live_words[word_index] = 0;
        }
        self.live_nonempty = 0;
    }

    #[inline]
    pub(super) fn is_consistent(&self) -> bool {
        self.consistent
    }
}

#[derive(Default)]
pub(super) struct InterferenceScratch {
    blocks: Vec<u32>,
    row_scratch: Vec<u32>,
    copy_rows: Vec<CopyRowState>,
    param_write_pairs: Vec<(u32, LiveRangePoint)>,
    events: Vec<(u32, u32, bool, u32)>,
    depth: Vec<u32>,
    live: Vec<u64>,
    live_nonempty: Vec<u64>,
    forward: Vec<u64>,
    reverse: Vec<u64>,
    equivalent: Vec<u64>,
    adj: Vec<u64>,
    tile_dirty: [u32; DIRECT_INTERF_WORDS],
    words: Vec<Word>,
}

// Exchange successively larger off-diagonal bit squares. This converts
// live lower rows at a higher row's definition into higher bits per lower
// row without enumerating the set bits of a dense tile.
fn transpose(tile: &mut [u64]) {
    for (shift, mask) in [
        (1, 0x5555_5555_5555_5555u64),
        (2, 0x3333_3333_3333_3333),
        (4, 0x0f0f_0f0f_0f0f_0f0f),
        (8, 0x00ff_00ff_00ff_00ff),
        (16, 0x0000_ffff_0000_ffff),
        (32, 0x0000_0000_ffff_ffff),
    ] {
        if shift >= tile.len() {
            break;
        }
        for square in tile.chunks_exact_mut(2 * shift) {
            let (top, bottom) = square.split_at_mut(shift);
            for (upper, lower) in top.iter_mut().zip(bottom) {
                let swap = ((*upper >> shift) ^ *lower) & mask;
                *upper ^= swap << shift;
                *lower ^= swap;
            }
        }
    }
}

impl InterferenceScratch {
    pub(crate) fn buffer_bytes(&self) -> usize {
        (self.blocks.capacity() + self.row_scratch.capacity() + self.depth.capacity())
            * size_of::<u32>()
            + self.copy_rows.capacity() * size_of::<CopyRowState>()
            + self.param_write_pairs.capacity() * size_of::<(u32, LiveRangePoint)>()
            + self.events.capacity() * size_of::<(u32, u32, bool, u32)>()
            + (self.live.capacity()
                + self.live_nonempty.capacity()
                + self.forward.capacity()
                + self.reverse.capacity()
                + self.equivalent.capacity()
                + self.adj.capacity())
                * size_of::<u64>()
            + self.words.capacity() * size_of::<Word>()
    }

    pub(super) fn view<'a>(&'a self, rows: &'a [VirtualLiveRange]) -> InterferenceView<'a> {
        InterferenceView {
            rows,
            words: &self.words,
            published: None,
        }
    }

    pub(super) fn begin_direct(
        &mut self,
        register_count: usize,
    ) -> Option<DirectInterferenceBuilder<'_>> {
        if !(2..=DIRECT_INTERF_LIMIT).contains(&register_count) {
            return None;
        }
        let width = register_count.div_ceil(64);
        let needed = register_count * width;
        if self.adj.len() < needed {
            self.adj.resize(needed, 0u64);
        }
        self.tile_dirty[..width].fill(0);
        Some(DirectInterferenceBuilder {
            adj: &mut self.adj[..needed],
            tile_dirty: &mut self.tile_dirty,
            width,
            live_words: [0u64; DIRECT_INTERF_WORDS],
            live_nonempty: 0,
            entry_words: [0u64; DIRECT_INTERF_WORDS],
            entry_nonempty: 0,
            consistent: true,
        })
    }

    pub(super) fn discard_direct(&mut self, register_count: usize) {
        let width = register_count.div_ceil(64).min(DIRECT_INTERF_WORDS);
        for row_stripe in 0..width {
            let mut dirty = self.tile_dirty[row_stripe];
            if dirty == 0 {
                continue;
            }
            let first = row_stripe * 64;
            let end = (first + 64).min(register_count);
            while dirty != 0 {
                let col_stripe = dirty.trailing_zeros() as usize;
                dirty &= dirty - 1;
                for row in first..end {
                    self.adj[row * width + col_stripe] = 0;
                }
            }
            self.tile_dirty[row_stripe] = 0;
        }
        if self.adj.capacity() > DIRECT_RETAIN_WORDS {
            self.adj = Vec::new();
        }
    }

    pub(super) fn finish_direct(&mut self, inputs: CopyEquivalenceInputs<'_>, has_edge_subs: bool) {
        self.words.clear();
        let rows = inputs.virtual_rows;
        let row_count = rows.len();
        if row_count < 2 {
            return;
        }
        let width = row_count.div_ceil(64);
        let copies = self.prepare_copy_roots(inputs, has_edge_subs);
        let mut upper_dirty = [0u32; DIRECT_INTERF_WORDS];
        let mut tile = [0u64; 64];
        for row_stripe in 0..width {
            let dirty = self.tile_dirty[row_stripe];
            if dirty == 0 {
                continue;
            }
            let first = row_stripe * 64;
            let len = (row_count - first).min(64);
            let upper_bits = dirty & !((1u32 << row_stripe) - 1);
            upper_dirty[row_stripe] |= upper_bits;
            let mut lower_cols = dirty & ((1u32 << row_stripe) - 1);
            while lower_cols != 0 {
                let col_stripe = lower_cols.trailing_zeros() as usize;
                lower_cols &= lower_cols - 1;
                for offset in 0..len {
                    tile[offset] = self.adj[(first + offset) * width + col_stripe];
                }
                if len < 64 {
                    tile[len..64].fill(0);
                }
                transpose(&mut tile);
                let col_first = col_stripe * 64;
                let col_len = (row_count - col_first).min(64);
                for offset in 0..col_len {
                    self.adj[(col_first + offset) * width + row_stripe] |= tile[offset];
                }
                upper_dirty[col_stripe] |= 1u32 << row_stripe;
            }
            if (dirty & (1u32 << row_stripe)) != 0 {
                let side = len.next_power_of_two();
                for offset in 0..len {
                    tile[offset] = self.adj[(first + offset) * width + row_stripe];
                }
                if len < side {
                    tile[len..side].fill(0);
                }
                transpose(&mut tile[..side]);
                for offset in 0..len {
                    self.adj[(first + offset) * width + row_stripe] |= tile[offset];
                }
            }
        }
        if copies {
            if self.equivalent.len() < row_count {
                self.equivalent.resize(row_count, 0);
            }
            let mut active_cols = 0u32;
            for &mask in &upper_dirty[..width] {
                active_cols |= mask;
            }
            while active_cols != 0 {
                let col_stripe = active_cols.trailing_zeros() as usize;
                active_cols &= active_cols - 1;
                let col_base = col_stripe * 64;
                let group = &self.copy_rows[col_base..(col_base + 64).min(row_count)];
                for (bit, row) in group.iter().enumerate() {
                    self.equivalent[row.root as usize] |= 1u64 << bit;
                }
                let col_bit = 1u32 << col_stripe;
                for (row_stripe, &row_dirty) in upper_dirty.iter().enumerate().take(col_stripe + 1)
                {
                    if (row_dirty & col_bit) == 0 {
                        continue;
                    }
                    let first = row_stripe * 64;
                    let end = (first + 64).min(row_count);
                    for (offset, row) in self.copy_rows[first..end].iter().enumerate() {
                        self.adj[(first + offset) * width + col_stripe] &=
                            !self.equivalent[row.root as usize];
                    }
                }
                for row in group {
                    self.equivalent[row.root as usize] = 0;
                }
            }
        }
        for row_stripe in 0..width {
            let row_upper = upper_dirty[row_stripe];
            let first = row_stripe * 64;
            let end = (first + 64).min(row_count);
            if row_upper != 0 {
                for row in first..end {
                    let row_base = row * width;
                    self.adj[row_base + row_stripe] &= (u64::MAX - 1) << (row - first);
                    let mut cols = row_upper;
                    while cols != 0 {
                        let col_stripe = cols.trailing_zeros() as usize;
                        cols &= cols - 1;
                        let bits = self.adj[row_base + col_stripe];
                        if bits != 0 {
                            self.words.push(Word {
                                row: row as u32,
                                base: (col_stripe * 64) as u32,
                                bits,
                            });
                        }
                    }
                }
            }
            let mut clear_cols = self.tile_dirty[row_stripe] | row_upper;
            while clear_cols != 0 {
                let col_stripe = clear_cols.trailing_zeros() as usize;
                clear_cols &= clear_cols - 1;
                for row in first..end {
                    self.adj[row * width + col_stripe] = 0;
                }
            }
            self.tile_dirty[row_stripe] = 0;
        }
        if self.adj.capacity() > DIRECT_RETAIN_WORDS {
            self.adj = Vec::new();
        }
    }

    pub(super) fn build(&mut self, inputs: CopyEquivalenceInputs<'_>) {
        self.build_with_edge_subs(inputs, true);
    }

    pub(super) fn build_with_edge_subs(
        &mut self,
        inputs: CopyEquivalenceInputs<'_>,
        has_edge_subs: bool,
    ) {
        let rows = inputs.virtual_rows;
        let fragments = inputs.virtual_fragments;
        let copies = self.prepare_copy_roots(inputs, has_edge_subs);
        self.sweep(rows, fragments, copies);
    }

    pub(super) fn compute(
        &mut self,
        rows: &[VirtualLiveRange],
        fragments: &[LiveRangeFragment],
    ) -> VirtualInterferences {
        self.sweep(rows, fragments, false);
        self.view(rows).materialize()
    }

    // Each stripe owns 64 lower rows. A pair overlaps exactly when one
    // fragment starts while the other is live. Capture both orientations,
    // OR across all blocks, and retain only the strict upper triangle.
    // After sorting F fragments, processing costs O(F * words + V * words).
    // Workspace is linear in F + V plus nonempty output words. Popcount
    // visits at most V * words entries, independent of edge density.
    fn sweep(&mut self, rows: &[VirtualLiveRange], fragments: &[LiveRangeFragment], copies: bool) {
        self.words.clear();
        self.events.clear();
        if rows.len() < 2 {
            return;
        }
        for (index, row) in rows.iter().enumerate() {
            for fragment in &fragments[row.fragments.as_range()] {
                if fragment.start < fragment.end {
                    self.events
                        .push((fragment.block.0, fragment.start.0, true, index as u32));
                    self.events
                        .push((fragment.block.0, fragment.end.0, false, index as u32));
                }
            }
        }
        if self.events.is_empty() {
            return;
        }
        // Ends precede starts at a shared point. Depth also covers nested
        // fragments of the same register without removing it too early.
        self.events.sort_unstable();
        let width = rows.len().div_ceil(64);
        let nonempty_words = width.div_ceil(64);
        self.depth.clear();
        self.depth.resize(rows.len(), 0);
        self.live.clear();
        self.live.resize(width, 0);
        self.live_nonempty.clear();
        self.live_nonempty.resize(nonempty_words, 0);
        if copies {
            self.equivalent.resize(rows.len(), 0);
        }
        let mut stripe_start = 0usize;
        while stripe_start < width {
            let stripe_end = (stripe_start + SWEEP_TILE_STRIPES).min(width);
            let tile_stripes = stripe_end - stripe_start;
            let first_row = stripe_start * 64;
            let end_row = (stripe_end * 64).min(rows.len());
            let tile_rows = end_row - first_row;
            let stride = width - stripe_start;
            let forward_len = tile_rows * stride;
            if self.forward.len() < forward_len {
                self.forward.resize(forward_len, 0);
            }
            self.forward[..forward_len].fill(0);
            let reverse_rows = width * 64 - first_row;
            let reverse_len = reverse_rows * tile_stripes;
            if self.reverse.len() < reverse_len {
                self.reverse.resize(reverse_len, 0);
            }
            self.reverse[..reverse_len].fill(0);
            for &(_, _, start, row) in &self.events {
                let row = row as usize;
                if row < first_row {
                    continue;
                }
                let word_index = row >> 6;
                let bit = 1u64 << (row & 63);
                if !start {
                    self.depth[row] -= 1;
                    if self.depth[row] == 0 {
                        let updated = self.live[word_index] & !bit;
                        self.live[word_index] = updated;
                        if updated == 0 {
                            self.live_nonempty[word_index >> 6] &= !(1u64 << (word_index & 63));
                        }
                    }
                    continue;
                }
                self.depth[row] += 1;
                if row < end_row {
                    let offset = (row - first_row) * stride;
                    let first_meta = stripe_start >> 6;
                    for meta_index in first_meta..nonempty_words {
                        let mut meta_bits = self.live_nonempty[meta_index];
                        if meta_index == first_meta {
                            meta_bits &= u64::MAX << (stripe_start & 63);
                        }
                        while meta_bits != 0 {
                            let active_word =
                                (meta_index << 6) + meta_bits.trailing_zeros() as usize;
                            meta_bits &= meta_bits - 1;
                            self.forward[offset + active_word - stripe_start] |=
                                self.live[active_word];
                        }
                    }
                }
                let rev_base = (row - first_row) * tile_stripes;
                for local_stripe in 0..tile_stripes {
                    let live_stripe = self.live[stripe_start + local_stripe];
                    if live_stripe != 0 {
                        self.reverse[rev_base + local_stripe] |= live_stripe;
                    }
                }
                self.live[word_index] |= bit;
                self.live_nonempty[word_index >> 6] |= 1u64 << (word_index & 63);
            }
            let mut transpose_buf = [0u64; 64];
            for local_stripe in 0..tile_stripes {
                let stripe = stripe_start + local_stripe;
                let first = stripe * 64;
                let end = (first + 64).min(rows.len());
                let local_row_offset = first - first_row;
                for column in stripe..width {
                    let base = column * 64;
                    let side = if column == stripe {
                        (end - first).next_power_of_two()
                    } else {
                        64
                    };
                    let col_len = (rows.len().saturating_sub(base)).min(side);
                    let mut any_nonzero = false;
                    for row_offset in 0..col_len {
                        let bits = self.reverse
                            [(base + row_offset - first_row) * tile_stripes + local_stripe];
                        transpose_buf[row_offset] = bits;
                        any_nonzero |= bits != 0;
                    }
                    if any_nonzero {
                        if col_len < side {
                            transpose_buf[col_len..side].fill(0);
                        }
                        transpose(&mut transpose_buf[..side]);
                        for offset in 0..(end - first) {
                            self.forward
                                [(local_row_offset + offset) * stride + column - stripe_start] |=
                                transpose_buf[offset];
                        }
                    }
                    if copies {
                        let group = &self.copy_rows[base..(base + 64).min(rows.len())];
                        for (bit, row) in group.iter().enumerate() {
                            self.equivalent[row.root as usize] |= 1 << bit;
                        }
                        for (offset, row) in self.copy_rows[first..end].iter().enumerate() {
                            self.forward
                                [(local_row_offset + offset) * stride + column - stripe_start] &=
                                !self.equivalent[row.root as usize];
                        }
                        for row in group {
                            self.equivalent[row.root as usize] = 0;
                        }
                    }
                }
                for row in first..end {
                    let offset = (row - first_row) * stride + local_stripe;
                    let chunk = &mut self.forward[offset..offset + (width - stripe)];
                    chunk[0] &= (u64::MAX - 1) << (row - first);
                    for (column, &bits) in chunk.iter().enumerate() {
                        if bits != 0 {
                            self.words.push(Word {
                                row: row as u32,
                                base: ((stripe + column) * 64) as u32,
                                bits,
                            });
                        }
                    }
                }
            }
            stripe_start = stripe_end;
        }
        if self.forward.capacity() > DIRECT_RETAIN_WORDS {
            self.forward = Vec::new();
        }
        if self.reverse.capacity() > DIRECT_RETAIN_WORDS {
            self.reverse = Vec::new();
        }
    }
}

#[cfg(test)]
fn interference(
    rows: &[VirtualLiveRange],
    fragments: &[LiveRangeFragment],
) -> VirtualInterferences {
    InterferenceScratch::default().compute(rows, fragments)
}

#[inline]
fn is_pure_same_class_copy(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::CopyFloat64
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::PackedCopy256Reg
            | SelectedInstructionKind::PackedCopy512Reg
    )
}

#[inline]
fn register_live_at(fragments: &[LiveRangeFragment], point: LiveRangePoint) -> bool {
    if fragments.len() <= 8 {
        return fragments
            .iter()
            .any(|fragment| fragment.start <= point && point < fragment.end);
    }
    let position = fragments.partition_point(|fragment| fragment.start <= point);
    position > 0 && point < fragments[position - 1].end
}

impl InterferenceScratch {
    /// Filters out false interference edges between value-equivalent pure copies.
    ///
    /// Interval-overlap interference marks `dst = Copy(src)` as conflicting with
    /// `src` whenever `src` remains live after the copy (for example, base-pointer
    /// copies feeding `[base + offset]` loads/stores). When `dst` is defined solely
    /// by a pure same-class register copy from `src` and `src` is never written
    /// while `dst` is live, both registers hold the exact same value throughout
    /// their overlap and may safely share one physical register.
    fn prepare_copy_roots(
        &mut self,
        inputs: CopyEquivalenceInputs<'_>,
        has_edge_subs: bool,
    ) -> bool {
        let scratch = self;
        let CopyEquivalenceInputs {
            selected,
            virtual_rows,
            virtual_occurrences,
            virtual_fixed_constraints,
            virtual_fragments,
            block_domains,
            edge_transfers,
        } = inputs;
        const NO_ROW: u32 = u32::MAX;
        const MULTI_COPY: u32 = u32::MAX - 1;
        let row_count = virtual_rows.len();
        if row_count <= 1 {
            return false;
        }
        let any_possible_copy = (0..selected.blocks.len()).any(|block_index| {
            if let Some(copy_indices) = selected.blocks.block_pure_copy_indices(block_index) {
                !copy_indices.is_empty()
            } else {
                !selected
                    .blocks
                    .block_copy_affinities(block_index)
                    .is_some_and(|(affinities, malformed)| !malformed && affinities.is_empty())
            }
        });
        if !any_possible_copy {
            return false;
        }

        let mut rows_identity = true;
        let mut max_reg_id = 0usize;
        for (row_index, range) in virtual_rows.iter().enumerate() {
            let reg_id = range.virtual_register.0 as usize;
            if reg_id != row_index {
                rows_identity = false;
            }
            if reg_id > max_reg_id {
                max_reg_id = reg_id;
            }
        }
        scratch.row_scratch.clear();
        if !rows_identity {
            scratch.row_scratch.resize(max_reg_id + 1, NO_ROW);
            for (row_index, range) in virtual_rows.iter().enumerate() {
                let slot = &mut scratch.row_scratch[range.virtual_register.0 as usize];
                if *slot == NO_ROW {
                    *slot = row_index as u32;
                }
            }
        }
        let register_to_row = &scratch.row_scratch;
        let lookup_row = |register: VirtualRegisterId| -> Option<usize> {
            let reg_id = register.0 as usize;
            if rows_identity {
                (reg_id < row_count).then_some(reg_id)
            } else {
                register_to_row
                    .get(reg_id)
                    .copied()
                    .filter(|&row| row != NO_ROW)
                    .map(|row| row as usize)
            }
        };

        // Collect candidate pure same-class copies first so eligibility checks and
        // parameter-write collection only touch registers that actually participate
        // in a copy chain.
        scratch.copy_rows.clear();
        scratch.copy_rows.resize(
            row_count,
            CopyRowState {
                parent: NO_ROW,
                root: 0,
                param_start: 0,
                param_end: 0,
                is_copy_source: false,
            },
        );
        let copy_rows = &mut scratch.copy_rows;
        let mut candidate_copy_count = 0usize;
        for (block_index, block) in selected.blocks.iter().enumerate() {
            if let Some((affinities, false)) = selected.blocks.block_copy_affinities(block_index)
                && affinities.is_empty()
            {
                continue;
            }
            let mut process_copy = |instruction: &selected_instructions::SelectedInstruction| {
                if !is_pure_same_class_copy(instruction.kind) {
                    return;
                }
                let [source_op, dest_op] = instruction.operands.as_slice() else {
                    return;
                };
                if source_op.access != RegisterOperandAccess::Use
                    || dest_op.access != RegisterOperandAccess::Def
                    || source_op.early_clobber
                    || dest_op.early_clobber
                    || source_op.virtual_register == dest_op.virtual_register
                {
                    return;
                }
                let (Some(source_row), Some(dest_row)) = (
                    lookup_row(source_op.virtual_register),
                    lookup_row(dest_op.virtual_register),
                ) else {
                    return;
                };
                if virtual_rows[source_row].class != virtual_rows[dest_row].class {
                    return;
                }
                let existing_parent = copy_rows[dest_row].parent;
                if existing_parent == NO_ROW {
                    copy_rows[dest_row].parent = source_row as u32;
                    candidate_copy_count += 1;
                } else if existing_parent != MULTI_COPY {
                    copy_rows[dest_row].parent = MULTI_COPY;
                    candidate_copy_count -= 1;
                }
            };
            if let Some(copy_indices) = selected.blocks.block_pure_copy_indices(block_index) {
                for &instruction_index in copy_indices {
                    process_copy(&block.instructions[instruction_index as usize]);
                }
            } else {
                for instruction in &block.instructions {
                    process_copy(instruction);
                }
            }
        }
        if candidate_copy_count == 0 {
            return false;
        }

        let max_block_id = block_domains
            .iter()
            .map(|domain| domain.block.0 as usize)
            .max()
            .unwrap_or(0);
        scratch.blocks.clear();
        scratch.blocks.resize(max_block_id + 1, u32::MAX);
        let blocks = &mut scratch.blocks;
        for domain in block_domains {
            blocks[domain.block.0 as usize] = domain.start.0;
        }
        let block_start_of = |block: SelectedBlockId| -> Option<LiveRangePoint> {
            blocks
                .get(block.0 as usize)
                .copied()
                .filter(|&point| point != u32::MAX)
                .map(LiveRangePoint)
        };
        let entry_block_start = block_start_of(selected.entry_block);

        for (row_index, row_state) in copy_rows.iter_mut().enumerate() {
            if row_state.parent >= MULTI_COPY {
                continue;
            }
            let range = &virtual_rows[row_index];
            let mut def_count = 0u32;
            let mut has_use_def = false;
            for occurrence in &virtual_occurrences[range.occurrences.as_range()] {
                match occurrence.access {
                    RegisterOperandAccess::Use => {}
                    RegisterOperandAccess::Def => def_count += 1,
                    RegisterOperandAccess::UseDef => has_use_def = true,
                }
            }
            let has_entry_constraint = virtual_fixed_constraints
                [range.fixed_constraints.as_range()]
            .iter()
            .any(|constraint| matches!(constraint.site, VirtualFixedConstraintSite::Entry));
            let live_at_entry = entry_block_start.is_some_and(|entry_start| {
                register_live_at(&virtual_fragments[range.fragments.as_range()], entry_start)
            });
            if def_count != 1 || has_use_def || has_entry_constraint || live_at_entry {
                row_state.parent = NO_ROW;
                candidate_copy_count -= 1;
            }
        }
        if candidate_copy_count == 0 {
            return false;
        }

        for row_index in 0..row_count {
            let parent = copy_rows[row_index].parent;
            if parent < MULTI_COPY {
                copy_rows[parent as usize].is_copy_source = true;
            }
        }

        scratch.param_write_pairs.clear();
        let parameter_write_pairs = &mut scratch.param_write_pairs;
        let mut record_param_write =
            |parameter: VirtualRegisterId, target_block: SelectedBlockId| {
                if let Some(param_row) = lookup_row(parameter) {
                    if copy_rows[param_row].parent < MULTI_COPY {
                        copy_rows[param_row].parent = NO_ROW;
                        candidate_copy_count -= 1;
                    }
                    if copy_rows[param_row].is_copy_source
                        && let Some(start_point) = block_start_of(target_block)
                    {
                        parameter_write_pairs.push((param_row as u32, start_point));
                    }
                }
            };
        for transfer in edge_transfers {
            record_param_write(transfer.parameter, transfer.target);
        }
        if has_edge_subs {
            for block in &selected.blocks {
                for successor in terminator_successors(&block.terminator) {
                    for binding in &successor.bindings {
                        if let SelectedValueTransport::Registers { parameter, .. } =
                            binding.transport
                        {
                            record_param_write(parameter, successor.block);
                        }
                    }
                    if let Some(case) = &successor.structural_case {
                        for payload in &case.payloads {
                            if let SelectedCasePayloadTransport::Registers { parameter, .. } =
                                payload.transport
                            {
                                record_param_write(parameter, successor.block);
                            }
                        }
                    }
                }
            }
        }
        if candidate_copy_count == 0 {
            return false;
        }

        if parameter_write_pairs.len() > 1 {
            parameter_write_pairs.sort_unstable();
            parameter_write_pairs.dedup();
        }
        for (pair_index, &(row_id, _)) in parameter_write_pairs.iter().enumerate() {
            let slot = &mut copy_rows[row_id as usize];
            let pos = pair_index as u32;
            if slot.param_start == slot.param_end {
                slot.param_start = pos;
            }
            slot.param_end = pos + 1;
        }

        let source_written_while_dest_live = |copy_rows: &[CopyRowState],
                                              source_row: usize,
                                              dest_row: usize|
         -> bool {
            let dest_fragments = &virtual_fragments[virtual_rows[dest_row].fragments.as_range()];
            if dest_fragments.is_empty() {
                return false;
            }
            for occurrence in &virtual_occurrences[virtual_rows[source_row].occurrences.as_range()]
            {
                if occurrence.access != RegisterOperandAccess::Use
                    && register_live_at(dest_fragments, occurrence.point)
                {
                    return true;
                }
            }
            let source = copy_rows[source_row];
            let start = source.param_start as usize;
            let end = source.param_end as usize;
            for &(_, entry_point) in &parameter_write_pairs[start..end] {
                if register_live_at(dest_fragments, entry_point) {
                    return true;
                }
            }
            false
        };

        let mut any_valid_copy = false;
        for dest_row in 0..row_count {
            let source_row = copy_rows[dest_row].parent;
            if source_row >= MULTI_COPY {
                continue;
            }
            if source_written_while_dest_live(copy_rows, source_row as usize, dest_row) {
                copy_rows[dest_row].parent = NO_ROW;
            } else {
                any_valid_copy = true;
            }
        }
        if !any_valid_copy {
            return false;
        }

        for (row_index, row_state) in copy_rows.iter_mut().enumerate() {
            row_state.root = row_index as u32;
        }
        for row_index in 0..row_count {
            let direct_parent = copy_rows[row_index].parent;
            if direct_parent >= MULTI_COPY {
                continue;
            }
            let mut root = direct_parent as usize;
            let mut steps = 0usize;
            while steps < row_count {
                let next = copy_rows[root].parent;
                if next >= MULTI_COPY {
                    break;
                }
                let next_row = next as usize;
                if next_row == row_index
                    || virtual_rows[next_row].class != virtual_rows[row_index].class
                    || source_written_while_dest_live(copy_rows, next_row, row_index)
                {
                    break;
                }
                root = next_row;
                steps += 1;
            }
            if root != row_index
                && (steps == 0 || !source_written_while_dest_live(copy_rows, root, row_index))
            {
                copy_rows[row_index].root = root as u32;
            }
        }

        true
    }
}

#[cfg(test)]
mod tests;
