//! Loop-local MIN distance for values competing at a failed definition.
use std::cmp::Reverse;
use std::collections::BinaryHeap;

use selected_instructions::{
    BlockPointDomain, FunctionLiveRanges, LiveRangePoint, VirtualLiveRange, VirtualRegisterId,
};

pub(super) struct PressureSite<'a> {
    ranges: &'a FunctionLiveRanges,
    topology: &'a super::candidates::LoopTopology,
    block: BlockPointDomain,
    point: LiveRangePoint,
}

impl<'a> PressureSite<'a> {
    pub(super) fn at_definition(
        ranges: &'a FunctionLiveRanges,
        topology: &'a super::candidates::LoopTopology,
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
                let depth = topology.depths.get(block.block.0 as usize).copied()?;
                (depth > 0).then_some((depth, Reverse(occ.point), block))
            })
            .max_by_key(|&(depth, point, _)| (depth, point))
            .map(|(_, point, block)| (*block, point.0))?;
        Some(Self {
            ranges,
            topology,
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
            for transfer in self
                .ranges
                .edge_transfers
                .iter()
                .filter(|t| t.source == block && t.argument == range.virtual_register)
            {
                best = best.min((
                    exits + self.topology.exits_on((block, transfer.target)),
                    end,
                ));
            }
            for edge in range.edge_connectors.iter().filter(|e| e.source == block) {
                let Some((idx, target)) = self
                    .ranges
                    .block_domains
                    .get(edge.target.0 as usize)
                    .filter(|d| d.block == edge.target)
                    .map(|d| (edge.target.0 as usize, d))
                    .or_else(|| {
                        self.ranges
                            .block_domains
                            .iter()
                            .enumerate()
                            .find(|(_, d)| d.block == edge.target)
                    })
                else {
                    continue;
                };
                let cost = (exits + self.topology.exits_on((block, target.block)), end);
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

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterOperandAccess};
    use selected_instructions::{
        LiveRangeEdgeConnector, LiveRangeFragment, LivenessPosition, SelectedBlockId,
        SelectedInstructionId, VirtualOccurrence,
    };
    use semantic_vocabulary::{BlockId, MachineId};

    #[test]
    fn back_edge_reaches_an_earlier_read_but_a_redefinition_kills_that_path() {
        let block = SelectedBlockId(0);
        let domain = BlockPointDomain {
            block,
            source_block: BlockId::new(1).unwrap(),
            start: LiveRangePoint(0),
            end: LiveRangePoint(20),
        };
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: vec![domain],
            virtual_registers: vec![],
            tied_pairs: vec![],
            edge_transfers: vec![],
            copy_affinities: vec![],
            consecutive_tuples: vec![],
            early_clobbers: vec![],
            architectural_units: vec![],
            interference: vec![].into(),
        };
        let topology = super::super::candidates::LoopTopology::default();
        let site = PressureSite {
            ranges: &ranges,
            topology: &topology,
            block: domain,
            point: LiveRangePoint(12),
        };
        let occurrence = |point, access| VirtualOccurrence {
            point: LiveRangePoint(point),
            position: LivenessPosition(point),
            instruction: SelectedInstructionId(point),
            operand: 0,
            access,
        };
        let mut range = VirtualLiveRange {
            virtual_register: VirtualRegisterId(1),
            class: RegisterClassId(0),
            occurrences: vec![occurrence(3, RegisterOperandAccess::Use)],
            fixed_constraints: vec![],
            fragments: vec![LiveRangeFragment {
                block,
                start: domain.start,
                end: domain.end,
            }],
            edge_connectors: vec![LiveRangeEdgeConnector {
                source: block,
                target: block,
                terminator: SelectedInstructionId(19),
                polarity_ordinal: 0,
                psi_edge: None,
            }],
        };
        assert_eq!(site.distance(&range), Some((0, 11)));
        range
            .occurrences
            .push(occurrence(16, RegisterOperandAccess::UseDef));
        assert_eq!(site.distance(&range), Some((0, 4)));
        range.occurrences[1].access = RegisterOperandAccess::Def;
        assert_eq!(site.distance(&range), Some((u32::MAX, u64::MAX)));
    }
}
