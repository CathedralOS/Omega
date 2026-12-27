// Verifies that a virtual register's live-range fragments, legality spans, and
// edge connectors form a contiguous, topologically ordered tree.

use crate::FixedPrecoloredSplitRequirementError;
use register_homes::{VirtualLegalitySpan, VirtualRegisterAllocationLegality};
use selected_instructions::{
    LiveRangeEdgeConnector, LiveRangeFragment, SelectedBlockId, VirtualLiveRange,
};

const ADMITTED_INLINE_BITS: usize = 256; // Block IDs `0..256` live in the inline bitset without heap allocation.

#[inline]
fn hash_block_id(block: SelectedBlockId) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, block.0)
}

#[derive(Default)]
struct AdmittedBlockSet {
    inline_words: [u64; 4], // Inline bitset for block IDs `< ADMITTED_INLINE_BITS`.
    overflow: arena::InlineProbeTable<SelectedBlockId>, // High block IDs `>= ADMITTED_INLINE_BITS`.
}

impl AdmittedBlockSet {
    fn contains(&self, block: SelectedBlockId) -> bool {
        let bit_index = block.0 as usize;
        if bit_index < ADMITTED_INLINE_BITS {
            return (self.inline_words[bit_index >> 6] & (1u64 << (bit_index & 63))) != 0;
        }
        let hash = hash_block_id(block);
        self.overflow.contains(hash, |&existing| existing == block)
    }

    fn insert(&mut self, block: SelectedBlockId) {
        let bit_index = block.0 as usize;
        if bit_index < ADMITTED_INLINE_BITS {
            self.inline_words[bit_index >> 6] |= 1u64 << (bit_index & 63);
            return;
        }
        let hash = hash_block_id(block);
        let _ = self
            .overflow
            .insert_unique(hash, |&existing| existing == block, block);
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
        assert!(set.overflow.is_promoted());
        assert_eq!(set.overflow.len(), 36);
        for step in 0u32..36 {
            assert!(set.contains(SelectedBlockId(300 + step * 5)));
        }
        assert!(!set.contains(SelectedBlockId(9999)));
    }
}
