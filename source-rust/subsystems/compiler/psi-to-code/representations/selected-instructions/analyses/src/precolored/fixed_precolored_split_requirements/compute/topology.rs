// Verifies that a virtual register's live-range fragments, legality spans, and
// edge connectors form a contiguous, topologically ordered tree.

use crate::FixedPrecoloredSplitRequirementError;
use register_homes::{VirtualLegalitySpan, VirtualRegisterAllocationLegality};
use selected_instructions::{
    LiveRangeEdgeConnector, LiveRangeFragment, SelectedBlockId, VirtualLiveRange,
};

const ADMITTED_INLINE_BITS: usize = 256; // Block IDs `0..256` live in the inline bitset without heap allocation.
const ADMITTED_OVERFLOW_INLINE_LIMIT: usize = 16; // Linear scan threshold for overflow block IDs before hashing.
const EMPTY_SLOT: u32 = u32::MAX; // Sentinel for unoccupied open-addressing slots.

#[inline]
fn hash_block_id(block: SelectedBlockId) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, block.0)
}

#[derive(Default)]
struct AdmittedBlockSet {
    inline_words: [u64; 4], // Inline bitset for block IDs `< ADMITTED_INLINE_BITS`.
    overflow_entries: Vec<SelectedBlockId>, // High block IDs `>= ADMITTED_INLINE_BITS`.
    overflow_slots: Option<std::sync::Arc<[u32]>>, // Open-addressed hash table over `overflow_entries`, allocated past `ADMITTED_OVERFLOW_INLINE_LIMIT`.
}

impl AdmittedBlockSet {
    fn contains(&self, block: SelectedBlockId) -> bool {
        let bit_index = block.0 as usize;
        if bit_index < ADMITTED_INLINE_BITS {
            return (self.inline_words[bit_index >> 6] & (1u64 << (bit_index & 63))) != 0;
        }
        let Some(slots) = self.overflow_slots.as_deref() else {
            return self.overflow_entries.contains(&block);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (hash_block_id(block) as usize) & slot_mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return false;
            }
            if self.overflow_entries[entry_slot as usize] == block {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn insert(&mut self, block: SelectedBlockId) {
        let bit_index = block.0 as usize;
        if bit_index < ADMITTED_INLINE_BITS {
            self.inline_words[bit_index >> 6] |= 1u64 << (bit_index & 63);
            return;
        }
        if self.contains(block) {
            return;
        }
        let entry_index = self.overflow_entries.len();
        self.overflow_entries.push(block);
        if self.overflow_slots.is_some() {
            if self.overflow_entries.len() * 2
                > self.overflow_slots.as_ref().map_or(0, |slots| slots.len())
            {
                self.rehash_overflow();
            } else {
                self.place_overflow_slot(entry_index);
            }
        } else if self.overflow_entries.len() > ADMITTED_OVERFLOW_INLINE_LIMIT {
            self.rehash_overflow();
        }
    }

    fn rehash_overflow(&mut self) {
        let slot_count = (self.overflow_entries.len() * 2)
            .next_power_of_two()
            .max(32);
        let mut slots = vec![EMPTY_SLOT; slot_count];
        let slot_mask = slot_count - 1;
        for (entry_index, &entry_block) in self.overflow_entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("admitted block set exceeded u32 index limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "admitted block set exceeded u32 index limit"
            );
            let mut slot_position = (hash_block_id(entry_block) as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.overflow_slots = Some(std::sync::Arc::from(slots));
    }

    fn place_overflow_slot(&mut self, entry_index: usize) {
        let entry_slot =
            u32::try_from(entry_index).expect("admitted block set exceeded u32 index limit");
        assert!(
            entry_slot != EMPTY_SLOT,
            "admitted block set exceeded u32 index limit"
        );
        let block_hash = hash_block_id(self.overflow_entries[entry_index]);
        let Some(slots) = self
            .overflow_slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
        else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (block_hash as usize) & slot_mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = entry_slot;
    }
}

pub(super) struct FragmentInput<'a> {
    pub(super) fragment: &'a LiveRangeFragment,
    pub(super) spans: &'a [VirtualLegalitySpan],
    pub(super) incoming: Option<LiveRangeEdgeConnector>,
}

pub(super) fn tree<'a>(
    function: usize,
    ranges: &'a selected_instructions::FunctionLiveRanges,
    range: &'a VirtualLiveRange,
    legality_fn: &'a register_homes::FunctionAllocationLegality,
    legality: &'a VirtualRegisterAllocationLegality,
) -> Result<Vec<FragmentInput<'a>>, FixedPrecoloredSplitRequirementError> {
    let register = range.virtual_register.0;
    let fragments = ranges.fragments(range);
    if fragments.is_empty() {
        return Err(
            FixedPrecoloredSplitRequirementError::MissingSourceFragment { function, register },
        );
    }
    let mut connectors: Vec<_> = ranges
        .edge_connectors(range)
        .iter()
        .map(|connector| (connector.target, Some(*connector)))
        .collect();
    // Reject blocks with multiple incoming connectors (merge nodes) so the
    // fragment graph is restricted to a forest/tree.
    if connectors.len() > 1 {
        connectors.sort_unstable_by_key(|&(target, _)| target);
        if connectors.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(
                FixedPrecoloredSplitRequirementError::UnsupportedCrossBlockRange {
                    function,
                    register,
                },
            );
        }
    }

    let all_spans = legality_fn.spans(legality);
    let mut span_offset = 0usize;
    let mut admitted = AdmittedBlockSet::default();
    let mut inputs = Vec::with_capacity(fragments.len());
    for fragment in fragments {
        if fragment.start > fragment.end {
            return Err(FixedPrecoloredSplitRequirementError::IntervalOverflow {
                function,
                register,
            });
        }
        let first_span = span_offset;
        let mut expected = fragment.start;
        while expected < fragment.end {
            let span = all_spans
                .get(span_offset)
                .filter(|span| {
                    span.block == fragment.block
                        && span.start == expected
                        && span.start < span.end
                        && span.end <= fragment.end
                })
                .ok_or(
                    FixedPrecoloredSplitRequirementError::NonCanonicalPointDomain {
                        function,
                        register,
                        point: expected.0,
                    },
                )?;
            expected = span.end;
            span_offset += 1;
        }
        let spans = &all_spans[first_span..span_offset];
        let incoming = connectors
            .binary_search_by_key(&fragment.block, |&(target, _)| target)
            .ok()
            .and_then(|entry_position| connectors[entry_position].1.take());
        // Every incoming connector must come from a block already admitted
        // earlier in `range.fragments`, rejecting back-edges and out-of-order trees.
        match incoming {
            Some(connector) if admitted.contains(connector.source) => {
                inputs.push(FragmentInput {
                    fragment,
                    spans,
                    incoming: Some(connector),
                });
            }
            None => {
                inputs.push(FragmentInput {
                    fragment,
                    spans,
                    incoming: None,
                });
            }
            _ => {
                return Err(
                    FixedPrecoloredSplitRequirementError::UnsupportedCrossBlockRange {
                        function,
                        register,
                    },
                );
            }
        }
        admitted.insert(fragment.block);
    }
    if span_offset != all_spans.len() {
        return Err(
            FixedPrecoloredSplitRequirementError::UnsupportedCrossBlockRange { function, register },
        );
    }
    Ok(inputs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn admitted_block_set_handles_dense_and_high_blocks() {
        let mut set = AdmittedBlockSet::default();
        for block_id in [0u32, 17, 255] {
            assert!(!set.contains(SelectedBlockId(block_id)));
            set.insert(SelectedBlockId(block_id));
            assert!(set.contains(SelectedBlockId(block_id)));
        }
        for step in (0u32..36).rev() {
            let block = SelectedBlockId(300 + step * 5);
            set.insert(block);
            set.insert(block);
        }
        assert!(set.overflow_slots.is_some());
        assert_eq!(set.overflow_entries.len(), 36);
        for step in 0u32..36 {
            assert!(set.contains(SelectedBlockId(300 + step * 5)));
        }
        assert!(!set.contains(SelectedBlockId(9999)));
    }
}
