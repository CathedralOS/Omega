//! Loop-local MIN distance for values competing at a failed definition.
use std::cmp::Reverse;
use std::collections::BinaryHeap;

use selected_instructions::{
    BlockPointDomain, FunctionLiveRanges, LiveRangePoint, VirtualLiveRange, VirtualRegisterId,
};

pub(super) struct PressureSite<'a> {
    ranges: &'a FunctionLiveRanges,
    depths: &'a [u32],
    block: BlockPointDomain,
    point: LiveRangePoint,
}

impl<'a> PressureSite<'a> {
    pub(super) fn at_definition(
        ranges: &'a FunctionLiveRanges,
        depths: &'a [u32],
        failed: &VirtualLiveRange,
    ) -> Option<Self> {
        // A home failure identifies a range, not a dynamic instruction. Use
        // its deepest loop definition as the eviction site. Keep the ordinary
        // whole-range policy for failures outside loops.
        let (block, point) = failed
            .occurrences
            .iter()
            .filter(|occ| occ.access.writes())
            .filter_map(|occ| {
                let block = ranges
                    .block_domains
                    .iter()
                    .find(|b| b.start <= occ.point && occ.point < b.end)?;
                let depth = depths.get(block.block.0 as usize).copied()?;
                (depth > 0).then_some((depth, Reverse(occ.point), block))
            })
            .max_by_key(|&(depth, point, _)| (depth, point))
            .map(|(_, point, block)| (*block, point.0))?;
        Some(Self {
            ranges,
            depths,
            block,
            point,
        })
    }

    // Lexicographic distance ensures crossing an exit always costs more
    // than any number of live-range points within the loop.
    pub(super) fn distance(&self, range: &VirtualLiveRange) -> Option<(u32, u64)> {
        if !range
            .fragments
            .iter()
            .any(|f| f.block == self.block.block && f.start <= self.point && self.point < f.end)
        {
            return None;
        }
        let mut best = (u32::MAX, u64::MAX);
        let mut queue = BinaryHeap::from([Reverse((0u32, 0u64, self.block.block, self.point))]);
        // Track block entries separately from the initial partial block so a
        // back edge can reach an earlier use in the starting block.
        let mut entries = vec![None; self.ranges.block_domains.len()];
        while let Some(Reverse((exits, steps, block, start))) = queue.pop() {
            if (exits, steps) >= best {
                break;
            }
            let Some(domain) = self
                .ranges
                .block_domains
                .get(block.0 as usize)
                .filter(|d| d.block == block)
                .or_else(|| self.ranges.block_domains.iter().find(|d| d.block == block))
            else {
                continue;
            };
            let next = range
                .occurrences
                .iter()
                .filter(|o| o.point >= start && o.point < domain.end)
                .filter(|o| {
                    o.point != self.point
                        || block != self.block.block
                        || steps != 0
                        || o.access.reads()
                })
                .min_by_key(|o| (o.point, !o.access.reads()));
            if let Some(occ) = next {
                if occ.access.reads() {
                    best = best.min((exits, steps + u64::from(occ.point.0 - start.0)));
                }
                continue;
            }
            let end = steps + u64::from(domain.end.0 - start.0);
            if self
                .ranges
                .edge_transfers
                .iter()
                .any(|t| t.source == block && t.argument == range.virtual_register)
            {
                best = best.min((exits, end));
            }
            for edge in range.edge_connectors.iter().filter(|e| e.source == block) {
                let Some((idx, target)) = self
                    .ranges
                    .block_domains
                    .iter()
                    .enumerate()
                    .find(|(_, d)| d.block == edge.target)
                else {
                    continue;
                };
                let depth = |b: usize| self.depths.get(b).copied().unwrap_or(0);
                let cost = (
                    exits + depth(block.0 as usize).saturating_sub(depth(target.block.0 as usize)),
                    end,
                );
                if entries[idx].is_none_or(|prior| cost < prior) {
                    entries[idx] = Some(cost);
                    queue.push(Reverse((cost.0, cost.1, target.block, target.start)));
                }
            }
        }
        Some(best)
    }
}

pub(super) fn range_for(
    ranges: &FunctionLiveRanges,
    reg: VirtualRegisterId,
) -> Option<&VirtualLiveRange> {
    ranges
        .virtual_registers
        .get(reg.0 as usize)
        .filter(|r| r.virtual_register == reg)
        .or_else(|| {
            ranges
                .virtual_registers
                .iter()
                .find(|r| r.virtual_register == reg)
        })
}
