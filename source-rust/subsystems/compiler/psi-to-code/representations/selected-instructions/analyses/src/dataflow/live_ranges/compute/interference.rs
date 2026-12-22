// Computes pairwise virtual-register `VirtualInterferences` from per-block live-range fragments using full-block bitsets and augmented interval trees.

use super::{
    BlockPointDomain, LiveRangeFragment, LiveRangePoint, RegisterOperandAccess, SelectedBlockId,
    VirtualFixedConstraintSite, VirtualInterference, VirtualInterferences, VirtualLiveRange,
};
use selected_instructions::{
    EdgeRegisterTransfer, SelectedCasePayloadTransport, SelectedFunction, SelectedInstructionKind,
    SelectedValueTransport, VirtualRegisterId, terminator_successors,
};

#[derive(Clone, Copy)]
struct Interval {
    start: u32,   // Inclusive fragment start point within its block.
    end: u32,     // Exclusive fragment end point (`start < end`).
    row: u32,     // Index into `rows: &[VirtualLiveRange]`.
    max_end: u32, // Subtree maximum `end` filled by `prepare` for implicit binary-tree pruning.
}

const _: () = assert!(std::mem::size_of::<Interval>() == 16);

fn prepare(intervals: &mut [Interval]) -> u32 {
    if intervals.is_empty() {
        return 0;
    }
    let middle = intervals.len() / 2;
    let (left, rest) = intervals.split_at_mut(middle);
    let (node, right) = rest.split_first_mut().expect("nonempty interval slice");
    node.max_end = node.end.max(prepare(left)).max(prepare(right));
    node.max_end
}

#[inline]
fn append_overlaps(
    intervals: &[Interval],
    frag_start: u32,
    frag_end: u32,
    lower_row: usize,
    lower_reg: selected_instructions::VirtualRegisterId,
    rows: &[VirtualLiveRange],
    seen: &mut [u32],
    stack: &mut [(u32, u32); 32],
    pairs: &mut VirtualInterferences,
) {
    if intervals.is_empty() {
        return;
    }
    let lower_row_u32 = lower_row as u32;
    let mut sp = 1usize;
    stack[0] = (0, intervals.len() as u32);
    while sp > 0 {
        sp -= 1;
        let (lo, hi) = stack[sp];
        let lo = lo as usize;
        let hi = hi as usize;
        let middle = lo + (hi - lo) / 2;
        let node = &intervals[middle];
        if node.max_end <= frag_start {
            continue;
        }
        if node.start < frag_end {
            if middle + 1 < hi {
                stack[sp] = ((middle + 1) as u32, hi as u32);
                sp += 1;
            }
            let higher_row = node.row as usize;
            if lower_row < higher_row && frag_start < node.end && seen[higher_row] != lower_row_u32
            {
                seen[higher_row] = lower_row_u32;
                pairs.push(VirtualInterference {
                    lower: lower_reg,
                    higher: rows[higher_row].virtual_register,
                });
            }
        }
        if lo < middle {
            stack[sp] = (lo as u32, middle as u32);
            sp += 1;
        }
    }
}

#[inline]
fn append_overlaps_to_bits(
    intervals: &[Interval],
    frag_start: u32,
    frag_end: u32,
    lower_row: usize,
    stack: &mut [(u32, u32); 32],
    interf_bits: &mut [u64],
    dirty_hi: &mut usize,
) {
    if intervals.is_empty() {
        return;
    }
    let mut sp = 1usize;
    stack[0] = (0, intervals.len() as u32);
    while sp > 0 {
        sp -= 1;
        let (lo, hi) = stack[sp];
        let lo = lo as usize;
        let hi = hi as usize;
        let middle = lo + (hi - lo) / 2;
        let node = &intervals[middle];
        if node.max_end <= frag_start {
            continue;
        }
        if node.start < frag_end {
            if middle + 1 < hi {
                stack[sp] = ((middle + 1) as u32, hi as u32);
                sp += 1;
            }
            let higher_row = node.row as usize;
            if lower_row < higher_row && frag_start < node.end {
                let w = higher_row >> 6;
                interf_bits[w] |= 1u64 << (higher_row & 63);
                if w + 1 > *dirty_hi {
                    *dirty_hi = w + 1;
                }
            }
        }
        if lo < middle {
            stack[sp] = (lo as u32, middle as u32);
            sp += 1;
        }
    }
}

#[cfg(test)]
pub(super) fn interference(rows: &[VirtualLiveRange]) -> VirtualInterferences {
    interference_with_domains(rows, &[])
}

pub(super) fn interference_with_domains(
    rows: &[VirtualLiveRange],
    block_domains: &[BlockPointDomain],
) -> VirtualInterferences {
    if rows.len() <= 1 {
        return VirtualInterferences::new();
    }
    let mut max_block_id = 0usize;
    let mut total_intervals = 0usize;
    for range in rows {
        for fragment in &range.fragments {
            if fragment.start < fragment.end {
                total_intervals += 1;
                let bid = fragment.block.0 as usize;
                if bid > max_block_id {
                    max_block_id = bid;
                }
            }
        }
    }
    if total_intervals == 0 {
        return VirtualInterferences::new();
    }

    let rows_sorted = rows
        .windows(2)
        .all(|pair| pair[0].virtual_register < pair[1].virtual_register);

    // Fast path when block IDs are dense (< 65536) and block domains are known: partition each
    // block's fragments into full-block live ranges (OR'd via word-parallel bitsets) and partial
    // fragments (linear-scanned up to `LINEAR_SCAN_LIMIT` or queried via an interval tree).
    if max_block_id < 65536 && !block_domains.is_empty() {
        let num_slots = max_block_id + 1;
        let word_count = rows.len().div_ceil(64);
        let mut block_bounds = vec![(u32::MAX, 0u32); num_slots];
        for domain in block_domains {
            let bid = domain.block.0 as usize;
            if bid < num_slots {
                block_bounds[bid] = (domain.start.0, domain.end.0);
            }
        }

        let mut full_lo = vec![word_count as u32; num_slots];
        let mut full_hi = vec![0u32; num_slots];
        let mut partial_counts = vec![0u32; num_slots];
        let mut total_partials = 0usize;
        for (row, range) in rows.iter().enumerate() {
            let w = (row >> 6) as u32;
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    let bid = fragment.block.0 as usize;
                    let (b_start, b_end) = block_bounds[bid];
                    if b_start < b_end && fragment.start.0 <= b_start && fragment.end.0 >= b_end {
                        if w < full_lo[bid] {
                            full_lo[bid] = w;
                        }
                        if w + 1 > full_hi[bid] {
                            full_hi[bid] = w + 1;
                        }
                    } else {
                        partial_counts[bid] += 1;
                        total_partials += 1;
                    }
                }
            }
        }

        let mut total_full_words = 0usize;
        for bid in 0..num_slots {
            if full_lo[bid] < full_hi[bid] {
                total_full_words += (full_hi[bid] - full_lo[bid]) as usize;
            }
        }

        const MAX_FULL_BITSET_WORDS: usize = 8_000_000;
        if total_full_words <= MAX_FULL_BITSET_WORDS {
            let mut full_offsets = vec![0u32; num_slots + 1];
            let mut partial_offsets = vec![0u32; num_slots + 1];
            for bid in 0..num_slots {
                let fw = full_hi[bid].saturating_sub(full_lo[bid]);
                full_offsets[bid + 1] = full_offsets[bid] + fw;
                partial_offsets[bid + 1] = partial_offsets[bid] + partial_counts[bid];
            }

            let mut full_bits = vec![0u64; total_full_words];
            let mut partial_cursors = partial_offsets[..num_slots].to_vec();
            let mut partial_intervals = vec![
                Interval {
                    start: 0,
                    end: 0,
                    row: 0,
                    max_end: 0,
                };
                total_partials
            ];

            for (row, range) in rows.iter().enumerate() {
                let row_u32 = row as u32;
                let w = (row >> 6) as u32;
                let bit = 1u64 << (row & 63);
                for fragment in &range.fragments {
                    if fragment.start < fragment.end {
                        let bid = fragment.block.0 as usize;
                        let (b_start, b_end) = block_bounds[bid];
                        if b_start < b_end && fragment.start.0 <= b_start && fragment.end.0 >= b_end
                        {
                            let idx = full_offsets[bid] as usize + (w - full_lo[bid]) as usize;
                            full_bits[idx] |= bit;
                        } else {
                            let pos = partial_cursors[bid] as usize;
                            partial_intervals[pos] = Interval {
                                start: fragment.start.0,
                                end: fragment.end.0,
                                row: row_u32,
                                max_end: 0,
                            };
                            partial_cursors[bid] = (pos + 1) as u32;
                        }
                    }
                }
            }

            const LINEAR_SCAN_LIMIT: usize = 32;
            for bid in 0..num_slots {
                let lo = partial_offsets[bid] as usize;
                let hi = partial_offsets[bid + 1] as usize;
                let len = hi - lo;
                if len > 1 {
                    let slice = &mut partial_intervals[lo..hi];
                    if !slice.is_sorted_by_key(|node| (node.start, node.row)) {
                        slice.sort_unstable_by_key(|node| (node.start, node.row));
                    }
                    if len > LINEAR_SCAN_LIMIT {
                        prepare(slice);
                    }
                }
            }

            let mut pairs = VirtualInterferences::new();
            let mut interf_bits = vec![0u64; word_count];
            let mut row_highers = Vec::<selected_instructions::VirtualRegisterId>::new();
            let mut stack = [(0u32, 0u32); 32];

            for (row, range) in rows.iter().enumerate() {
                if range.fragments.is_empty() {
                    continue;
                }
                let start_word = row >> 6;
                let mut dirty_hi = start_word;
                for fragment in &range.fragments {
                    if fragment.start >= fragment.end {
                        continue;
                    }
                    let bid = fragment.block.0 as usize;
                    let f_lo = full_lo[bid] as usize;
                    let f_hi = full_hi[bid] as usize;
                    let w_lo = f_lo.max(start_word);
                    if w_lo < f_hi {
                        let base = full_offsets[bid] as usize + (w_lo - f_lo);
                        let src = &full_bits[base..base + (f_hi - w_lo)];
                        let dst = &mut interf_bits[w_lo..f_hi];
                        for (d, &s) in dst.iter_mut().zip(src) {
                            *d |= s;
                        }
                        if f_hi > dirty_hi {
                            dirty_hi = f_hi;
                        }
                    }
                    let p_lo = partial_offsets[bid] as usize;
                    let p_hi = partial_offsets[bid + 1] as usize;
                    if p_lo < p_hi {
                        let (b_start, b_end) = block_bounds[bid];
                        let is_full = b_start < b_end
                            && fragment.start.0 <= b_start
                            && fragment.end.0 >= b_end;
                        let p_slice = &partial_intervals[p_lo..p_hi];
                        if is_full {
                            for p in p_slice {
                                let higher_row = p.row as usize;
                                if higher_row > row {
                                    let w = higher_row >> 6;
                                    interf_bits[w] |= 1u64 << (higher_row & 63);
                                    if w + 1 > dirty_hi {
                                        dirty_hi = w + 1;
                                    }
                                }
                            }
                        } else if p_slice.len() <= LINEAR_SCAN_LIMIT {
                            let frag_start = fragment.start.0;
                            let frag_end = fragment.end.0;
                            for p in p_slice {
                                if p.start >= frag_end {
                                    break;
                                }
                                let higher_row = p.row as usize;
                                if higher_row > row && frag_start < p.end {
                                    let w = higher_row >> 6;
                                    interf_bits[w] |= 1u64 << (higher_row & 63);
                                    if w + 1 > dirty_hi {
                                        dirty_hi = w + 1;
                                    }
                                }
                            }
                        } else {
                            append_overlaps_to_bits(
                                p_slice,
                                fragment.start.0,
                                fragment.end.0,
                                row,
                                &mut stack,
                                &mut interf_bits,
                                &mut dirty_hi,
                            );
                        }
                    }
                }
                if dirty_hi > start_word {
                    let bit_in_word = row & 63;
                    if bit_in_word == 63 {
                        interf_bits[start_word] = 0;
                    } else {
                        interf_bits[start_word] &= !0u64 << (bit_in_word + 1);
                    }
                    row_highers.clear();
                    for (offset, word) in interf_bits[start_word..dirty_hi].iter_mut().enumerate() {
                        let mut bits = *word;
                        if bits == 0 {
                            continue;
                        }
                        *word = 0;
                        let base_row = (start_word + offset) << 6;
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            row_highers.push(rows[base_row + b].virtual_register);
                        }
                    }
                    if !row_highers.is_empty() {
                        if !rows_sorted && row_highers.len() > 1 && !row_highers.is_sorted() {
                            row_highers.sort_unstable();
                        }
                        pairs.extend_lower_run_from_slice(range.virtual_register, &row_highers);
                    }
                }
            }

            if !rows_sorted {
                pairs.sort_unstable_and_dedup();
            }
            return pairs;
        }
    }

    let mut pairs = VirtualInterferences::new();
    let mut seen = vec![u32::MAX; rows.len()];
    let mut stack = [(0u32, 0u32); 32];

    if max_block_id < 65536 {
        let num_slots = max_block_id + 1;
        let mut counts = vec![0u32; num_slots];
        for range in rows {
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    counts[fragment.block.0 as usize] += 1;
                }
            }
        }
        let mut offsets = vec![0u32; num_slots + 1];
        for i in 0..num_slots {
            offsets[i + 1] = offsets[i] + counts[i];
        }
        let mut cursors = offsets[..num_slots].to_vec();
        let mut intervals = vec![
            Interval {
                start: 0,
                end: 0,
                row: 0,
                max_end: 0,
            };
            total_intervals
        ];
        for (row, range) in rows.iter().enumerate() {
            let row_u32 = row as u32;
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    let bid = fragment.block.0 as usize;
                    let pos = cursors[bid] as usize;
                    intervals[pos] = Interval {
                        start: fragment.start.0,
                        end: fragment.end.0,
                        row: row_u32,
                        max_end: 0,
                    };
                    cursors[bid] = (pos + 1) as u32;
                }
            }
        }
        for i in 0..num_slots {
            let lo = offsets[i] as usize;
            let hi = offsets[i + 1] as usize;
            if lo < hi {
                let slice = &mut intervals[lo..hi];
                if slice.len() > 1 && !slice.is_sorted_by_key(|node| (node.start, node.row)) {
                    slice.sort_unstable_by_key(|node| (node.start, node.row));
                }
                prepare(slice);
            }
        }
        for (row, range) in rows.iter().enumerate() {
            let first_pair = pairs.len();
            let lower_reg = range.virtual_register;
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    let bid = fragment.block.0 as usize;
                    let lo = offsets[bid] as usize;
                    let hi = offsets[bid + 1] as usize;
                    append_overlaps(
                        &intervals[lo..hi],
                        fragment.start.0,
                        fragment.end.0,
                        row,
                        lower_reg,
                        rows,
                        &mut seen,
                        &mut stack,
                        &mut pairs,
                    );
                }
            }
            pairs.sort_lower_tail(first_pair);
        }
    } else {
        let mut tagged = Vec::new();
        for (row, range) in rows.iter().enumerate() {
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    tagged.push((
                        fragment.block,
                        Interval {
                            start: fragment.start.0,
                            end: fragment.end.0,
                            row: row as u32,
                            max_end: 0,
                        },
                    ));
                }
            }
        }
        if tagged.len() > 1
            && !tagged.is_sorted_by_key(|&(block, node)| (block, node.start, node.row))
        {
            tagged.sort_unstable_by_key(|&(block, node)| (block, node.start, node.row));
        }
        let mut intervals = Vec::with_capacity(tagged.len());
        let mut block_ranges: Vec<(SelectedBlockId, usize, usize)> = Vec::new();
        let mut cursor = 0usize;
        while cursor < tagged.len() {
            let block = tagged[cursor].0;
            let start = intervals.len();
            while cursor < tagged.len() && tagged[cursor].0 == block {
                intervals.push(tagged[cursor].1);
                cursor += 1;
            }
            let end = intervals.len();
            prepare(&mut intervals[start..end]);
            block_ranges.push((block, start, end));
        }
        for (row, range) in rows.iter().enumerate() {
            let first_pair = pairs.len();
            let lower_reg = range.virtual_register;
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    let pos = block_ranges
                        .binary_search_by_key(&fragment.block, |&(b, _, _)| b)
                        .expect("fragment block indexed in block_ranges");
                    let (_, start, end) = block_ranges[pos];
                    append_overlaps(
                        &intervals[start..end],
                        fragment.start.0,
                        fragment.end.0,
                        row,
                        lower_reg,
                        rows,
                        &mut seen,
                        &mut stack,
                        &mut pairs,
                    );
                }
            }
            pairs.sort_lower_tail(first_pair);
        }
    }
    if !rows_sorted {
        pairs.sort_unstable_and_dedup();
    }
    pairs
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

/// Filters out false interference edges between value-equivalent pure copies.
///
/// Interval-overlap interference marks `dst = Copy(src)` as conflicting with
/// `src` whenever `src` remains live after the copy (for example, base-pointer
/// copies feeding `[base + offset]` loads/stores). When `dst` is defined solely
/// by a pure same-class register copy from `src` and `src` is never written
/// while `dst` is live, both registers hold the exact same value throughout
/// their overlap and may safely share one physical register.
pub(super) fn filter_copy_equivalent_interference(
    interference: VirtualInterferences,
    selected: &SelectedFunction,
    virtual_rows: &[VirtualLiveRange],
    block_domains: &[BlockPointDomain],
    edge_transfers: &[EdgeRegisterTransfer],
) -> VirtualInterferences {
    const NO_ROW: u32 = u32::MAX;
    let row_count = virtual_rows.len();
    if interference.is_empty() || row_count <= 1 {
        return interference;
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
    let reg_to_row = if rows_identity {
        Vec::new()
    } else {
        let mut table = vec![NO_ROW; max_reg_id + 1];
        for (row_index, range) in virtual_rows.iter().enumerate() {
            let slot = &mut table[range.virtual_register.0 as usize];
            if *slot == NO_ROW {
                *slot = row_index as u32;
            }
        }
        table
    };
    let lookup_row = |register: VirtualRegisterId| -> Option<usize> {
        let reg_id = register.0 as usize;
        if rows_identity {
            (reg_id < row_count).then_some(reg_id)
        } else {
            reg_to_row
                .get(reg_id)
                .copied()
                .filter(|&row| row != NO_ROW)
                .map(|row| row as usize)
        }
    };

    let max_block_id = block_domains
        .iter()
        .map(|domain| domain.block.0 as usize)
        .max()
        .unwrap_or(0);
    let mut block_starts = vec![LiveRangePoint(u32::MAX); max_block_id + 1];
    for domain in block_domains {
        block_starts[domain.block.0 as usize] = domain.start;
    }
    let block_start_of = |block: SelectedBlockId| -> Option<LiveRangePoint> {
        block_starts
            .get(block.0 as usize)
            .copied()
            .filter(|point| point.0 != u32::MAX)
    };
    let entry_block_start = block_start_of(selected.entry_block);

    let mut ineligible = vec![false; row_count];
    for (row_index, range) in virtual_rows.iter().enumerate() {
        let mut def_count = 0u32;
        let mut has_use_def = false;
        for occurrence in &range.occurrences {
            match occurrence.access {
                RegisterOperandAccess::Use => {}
                RegisterOperandAccess::Def => def_count += 1,
                RegisterOperandAccess::UseDef => has_use_def = true,
            }
        }
        let has_entry_constraint = range
            .fixed_constraints
            .iter()
            .any(|constraint| matches!(constraint.site, VirtualFixedConstraintSite::Entry));
        let live_at_entry = entry_block_start
            .is_some_and(|entry_start| register_live_at(&range.fragments, entry_start));
        if def_count != 1 || has_use_def || has_entry_constraint || live_at_entry {
            ineligible[row_index] = true;
        }
    }

    let mut param_write_pairs: Vec<(u32, LiveRangePoint)> = Vec::new();
    let mut record_param_write = |parameter: VirtualRegisterId, target_block: SelectedBlockId| {
        if let Some(param_row) = lookup_row(parameter) {
            ineligible[param_row] = true;
            if let Some(start_point) = block_start_of(target_block) {
                param_write_pairs.push((param_row as u32, start_point));
            }
        }
    };
    for transfer in edge_transfers {
        record_param_write(transfer.parameter, transfer.target);
    }
    for block in &selected.blocks {
        for successor in terminator_successors(&block.terminator) {
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers { parameter, .. } = binding.transport {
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

    let mut copy_parent = vec![NO_ROW; row_count];
    let mut candidate_copy_count = 0usize;
    for block in &selected.blocks {
        for instruction in &block.instructions {
            if !is_pure_same_class_copy(instruction.kind) {
                continue;
            }
            let [source_op, dest_op] = instruction.operands.as_slice() else {
                continue;
            };
            if source_op.access != RegisterOperandAccess::Use
                || dest_op.access != RegisterOperandAccess::Def
                || source_op.early_clobber
                || dest_op.early_clobber
                || source_op.virtual_register == dest_op.virtual_register
            {
                continue;
            }
            let (Some(source_row), Some(dest_row)) = (
                lookup_row(source_op.virtual_register),
                lookup_row(dest_op.virtual_register),
            ) else {
                continue;
            };
            if ineligible[dest_row]
                || virtual_rows[source_row].class != virtual_rows[dest_row].class
            {
                continue;
            }
            if copy_parent[dest_row] == NO_ROW {
                copy_parent[dest_row] = source_row as u32;
                candidate_copy_count += 1;
            } else {
                copy_parent[dest_row] = NO_ROW;
                ineligible[dest_row] = true;
            }
        }
    }
    if candidate_copy_count == 0 {
        return interference;
    }

    if param_write_pairs.len() > 1 {
        param_write_pairs.sort_unstable();
        param_write_pairs.dedup();
    }
    let mut param_write_offsets = Vec::new();
    let mut param_write_points = Vec::new();
    if !param_write_pairs.is_empty() {
        param_write_offsets.resize(row_count + 1, 0u32);
        for &(row_id, _) in &param_write_pairs {
            param_write_offsets[row_id as usize + 1] += 1;
        }
        for row_index in 0..row_count {
            param_write_offsets[row_index + 1] += param_write_offsets[row_index];
        }
        param_write_points.resize(param_write_pairs.len(), LiveRangePoint(0));
        let mut cursors = param_write_offsets[..row_count].to_vec();
        for &(row_id, point) in &param_write_pairs {
            let slot = cursors[row_id as usize] as usize;
            param_write_points[slot] = point;
            cursors[row_id as usize] += 1;
        }
    }

    let source_written_while_dest_live = |source_row: usize, dest_row: usize| -> bool {
        let dest_fragments = &virtual_rows[dest_row].fragments;
        if dest_fragments.is_empty() {
            return false;
        }
        for occurrence in &virtual_rows[source_row].occurrences {
            if occurrence.access != RegisterOperandAccess::Use
                && register_live_at(dest_fragments, occurrence.point)
            {
                return true;
            }
        }
        if !param_write_offsets.is_empty() {
            let start = param_write_offsets[source_row] as usize;
            let end = param_write_offsets[source_row + 1] as usize;
            for &entry_point in &param_write_points[start..end] {
                if register_live_at(dest_fragments, entry_point) {
                    return true;
                }
            }
        }
        false
    };

    let mut any_valid_copy = false;
    for (dest_row, parent_slot) in copy_parent.iter_mut().enumerate() {
        let source_row = *parent_slot;
        if source_row == NO_ROW {
            continue;
        }
        if source_written_while_dest_live(source_row as usize, dest_row) {
            *parent_slot = NO_ROW;
        } else {
            any_valid_copy = true;
        }
    }
    if !any_valid_copy {
        return interference;
    }

    let mut copy_root: Vec<u32> = (0..row_count as u32).collect();
    for row_index in 0..row_count {
        let direct_parent = copy_parent[row_index];
        if direct_parent == NO_ROW {
            continue;
        }
        let mut root = direct_parent as usize;
        let mut steps = 0usize;
        while steps < row_count {
            let next = copy_parent[root];
            if next == NO_ROW {
                break;
            }
            let next_row = next as usize;
            if next_row == row_index
                || virtual_rows[next_row].class != virtual_rows[row_index].class
                || source_written_while_dest_live(next_row, row_index)
            {
                break;
            }
            root = next_row;
            steps += 1;
        }
        if root != row_index && !source_written_while_dest_live(root, row_index) {
            copy_root[row_index] = root as u32;
        }
    }

    let should_keep = |edge: VirtualInterference| -> bool {
        let (Some(lower_row), Some(higher_row)) = (lookup_row(edge.lower), lookup_row(edge.higher))
        else {
            return true;
        };
        if copy_root[lower_row] != copy_root[higher_row] {
            return true;
        }
        virtual_rows[lower_row].class != virtual_rows[higher_row].class
    };

    let any_removed = interference.iter().any(|edge| !should_keep(edge));
    if !any_removed {
        return interference;
    }

    let mut filtered = VirtualInterferences::new();
    for edge in interference.iter() {
        if should_keep(edge) {
            filtered.push(edge);
        }
    }
    filtered
}

#[cfg(test)]
mod tests;
