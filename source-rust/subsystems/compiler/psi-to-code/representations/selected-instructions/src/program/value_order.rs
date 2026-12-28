// A block's relations are conjunctive facts about its canonical, immutable
// registers. Distinct predecessors have already been joined by selection.
use std::sync::Arc;

use operation_evidence::value_ranges::ValueOrder;

use crate::{SelectedBlockId, SelectedValueRanges, VirtualRegisterId};

type Entry = (
    SelectedBlockId,
    VirtualRegisterId,
    VirtualRegisterId,
    ValueOrder,
);

/// Canonical input to the two block-indexed tables. Keep the smaller endpoint
/// first so both orientations use the same lookup and the same remapping.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct SelectedValueOrder {
    entries: Box<[Entry]>,
}

impl SelectedValueOrder {
    pub fn from_entries(entries: impl IntoIterator<Item = Entry>) -> Self {
        let mut rows: Vec<_> = entries
            .into_iter()
            .filter_map(|(block, left, right, order)| {
                if left == right {
                    return None;
                }
                let (first, second, relation) = canonical(left, right, order);
                Some((block, first, second, relation))
            })
            .collect();
        rows.sort_unstable_by_key(|&(block, left, right, _)| (block, left, right));
        rows.dedup_by(|next, previous| {
            let same = (next.0, next.1, next.2) == (previous.0, previous.1, previous.2);
            if same {
                previous.3 = previous.3.intersect(next.3);
            }
            same
        });
        // A contradictory intersection cannot license a branch fold.
        rows.retain(|row| (1..ValueOrder::ANY.raw_bits()).contains(&row.3.raw_bits()));
        Self {
            entries: rows.into_boxed_slice(),
        }
    }

    /// Share one allocation for both CSR directories. With orders, the first
    /// directory addresses triples of words after both directories. Its first
    /// offset gives the total directory length. Without orders, the interval
    /// directory starts at zero and occupies the whole allocation.
    pub(super) fn index(&self, intervals: &[u32]) -> Arc<[u32]> {
        if self.entries.is_empty() {
            return intervals.into();
        }
        let start = intervals.len() * 2;
        let length = start + self.entries.len() * 3;
        if u32::try_from(length).is_err()
            || self
                .entries
                .last()
                .is_some_and(|row| row.0.0 as usize + 1 >= intervals.len())
        {
            // A malformed block domain or an unrepresentable table carries no orders.
            return intervals.into();
        }
        let mut words = Vec::with_capacity(length);
        words.resize(intervals.len(), start as u32);
        words.extend_from_slice(intervals);
        for &(block, left, right, order) in self.entries.iter() {
            words[block.0 as usize + 1] += 3;
            words.extend([left.0, right.0, u32::from(order.raw_bits())]);
        }
        for index in 1..intervals.len() {
            words[index] += words[index - 1] - start as u32;
        }
        words.into()
    }
}

fn canonical(
    left: VirtualRegisterId,
    right: VirtualRegisterId,
    order: ValueOrder,
) -> (VirtualRegisterId, VirtualRegisterId, ValueOrder) {
    if left < right {
        (left, right, order)
    } else {
        (right, left, order.reversed())
    }
}

fn relation(bits: u32) -> Option<ValueOrder> {
    match bits {
        1 => Some(ValueOrder::LESS),
        2 => Some(ValueOrder::EQUAL),
        3 => Some(ValueOrder::LESS_OR_EQUAL),
        4 => Some(ValueOrder::LESS.reversed()),
        5 => Some(ValueOrder::EQUAL.negated()),
        6 => Some(ValueOrder::LESS_OR_EQUAL.reversed()),
        _ => None,
    }
}

impl SelectedValueRanges {
    pub fn set_order(&mut self, order: SelectedValueOrder) {
        self.block_offsets = order.index(self.interval_offsets());
    }

    pub fn block_count(&self) -> Option<usize> {
        self.interval_offsets().len().checked_sub(1)
    }

    pub(super) fn interval_offsets(&self) -> &[u32] {
        let start = self.block_offsets.first().copied().unwrap_or(0) as usize;
        if start == 0 {
            &self.block_offsets
        } else {
            self.block_offsets.get(start / 2..start).unwrap_or_default()
        }
    }

    pub(super) fn has_orders(&self) -> bool {
        self.block_offsets.first().is_some_and(|&start| start != 0)
    }

    pub(super) fn order_operand_count(&self) -> usize {
        let start = self.block_offsets.first().copied().unwrap_or(0) as usize;
        if start == 0 {
            return 0;
        }
        self.block_offsets.len().saturating_sub(start) / 3 * 2
    }

    fn order_rows(&self, block: SelectedBlockId) -> Option<&[[u32; 3]]> {
        let index = block.0 as usize;
        let first = *self.block_offsets.first()? as usize;
        if index + 1 >= first / 2 || !first.is_multiple_of(2) || first > self.block_offsets.len() {
            return None;
        }
        let start = self.block_offsets[index] as usize;
        let end = self.block_offsets[index + 1] as usize;
        let (rows, tail) = self.block_offsets.get(start..end)?.as_chunks::<3>();
        (start >= first && tail.is_empty()).then_some(rows)
    }

    /// Query only this block's proved mathematical ordering. An absent row
    /// provides no fact, even for a pair known in a predecessor.
    pub fn order_at_block(
        &self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
        block: SelectedBlockId,
    ) -> Option<ValueOrder> {
        if left == right {
            return None;
        }
        let rows = self.order_rows(block)?;
        let key = (left.min(right).0, left.max(right).0);
        let position = rows
            .binary_search_by_key(&key, |row| (row[0], row[1]))
            .ok()?;
        let order = relation(rows[position][2])?;
        Some(if left < right {
            order
        } else {
            order.reversed()
        })
    }

    pub(super) fn orders(&self) -> impl Iterator<Item = Entry> + '_ {
        let count = if self.has_orders() {
            self.block_count().unwrap_or(0)
        } else {
            0
        };
        (0..count).flat_map(|index| {
            let block = SelectedBlockId(index as u32);
            self.order_rows(block)
                .unwrap_or_default()
                .iter()
                .filter_map(move |&[left, right, bits]| {
                    Some((
                        block,
                        VirtualRegisterId(left),
                        VirtualRegisterId(right),
                        relation(bits)?,
                    ))
                })
        })
    }

    pub(super) fn verify_orders(&self) -> Result<(), &'static str> {
        if !self.has_orders() {
            return Ok(());
        }
        let count = self
            .block_count()
            .filter(|&count| count != 0 && self.order_operand_count() != 0)
            .ok_or("invalid selected order directory")?;
        if self.block_offsets[count] as usize != self.block_offsets.len() {
            return Err("selected order terminal offset disagrees with entry length");
        }
        for index in 0..count {
            let rows = self
                .order_rows(SelectedBlockId(index as u32))
                .ok_or("invalid selected order offsets")?;
            if rows
                .iter()
                .any(|&[left, right, bits]| left >= right || relation(bits).is_none())
                || rows.windows(2).any(|pair| pair[0][..2] >= pair[1][..2])
            {
                return Err("invalid or unsorted selected order");
            }
        }
        Ok(())
    }
}
