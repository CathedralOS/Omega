//! Loop-local MIN distance for values competing at a failed definition.
use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

use selected_instructions::{
    BlockPointDomain, FunctionLiveRanges, LiveRangePoint, SelectedBlockId, VirtualLiveRange,
    VirtualRegisterId,
};

#[derive(Default)]
struct DistanceScratch {
    generation: u32,
    entries: Vec<(u32, (u32, u64))>,
    queue: BinaryHeap<Reverse<(u32, u64, usize, SelectedBlockId, LiveRangePoint)>>,
}

impl DistanceScratch {
    fn reset(&mut self, block_count: usize) -> u32 {
        self.queue.clear();
        if self.entries.len() < block_count {
            self.entries.resize(block_count, (0, (u32::MAX, u64::MAX)));
        }
        if self.generation == u32::MAX {
            self.entries[..block_count].fill((0, (u32::MAX, u64::MAX)));
            self.generation = 1;
        } else {
            self.generation += 1;
        }
        self.generation
    }
}

pub(super) struct PressureSite<'a> {
    ranges: &'a FunctionLiveRanges,
    topology: &'a super::candidates::LoopTopology,
    block: BlockPointDomain,
    point: LiveRangePoint,
    scratch: RefCell<DistanceScratch>,
}

fn find_block_domain(
    ranges: &FunctionLiveRanges,
    block: SelectedBlockId,
) -> Option<(usize, &BlockPointDomain)> {
    ranges
        .block_domains
        .get(block.0 as usize)
        .filter(|d| d.block == block)
        .map(|d| (block.0 as usize, d))
        .or_else(|| {
            ranges
                .block_domains
                .iter()
                .enumerate()
                .find(|(_, d)| d.block == block)
        })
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
            scratch: RefCell::new(DistanceScratch::default()),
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
        let Some((_, start_domain)) = find_block_domain(self.ranges, self.block.block) else {
            return Some(best);
        };
        // Fast path: check the starting partial block before touching or
        // allocating any Dijkstra scratch state.
        let first_next = range
            .occurrences
            .iter()
            .filter(|o| o.point >= self.point && o.point < start_domain.end)
            .filter(|o| o.point != self.point || o.access.reads())
            .min_by_key(|o| (o.point, !o.access.reads()));
        if let Some(occ) = first_next {
            if occ.access.reads() {
                best = (0, u64::from(occ.point.0 - self.point.0));
            }
            return Some(best);
        }
        let start_end = u64::from(start_domain.end.0 - self.point.0);
        let has_range_transfers = !self.ranges.edge_transfers.is_empty()
            && self
                .ranges
                .edge_transfers
                .iter()
                .any(|t| t.argument == range.virtual_register);
        if has_range_transfers {
            for transfer in
                self.ranges.edge_transfers.iter().filter(|t| {
                    t.source == self.block.block && t.argument == range.virtual_register
                })
            {
                best = best.min((
                    self.topology.exits_on((self.block.block, transfer.target)),
                    start_end,
                ));
            }
        }
        if !range
            .edge_connectors
            .iter()
            .any(|e| e.source == self.block.block)
        {
            return Some(best);
        }

        let mut scratch = self.scratch.borrow_mut();
        let generation = scratch.reset(self.ranges.block_domains.len());
        for edge in range
            .edge_connectors
            .iter()
            .filter(|e| e.source == self.block.block)
        {
            let Some((idx, target)) = find_block_domain(self.ranges, edge.target) else {
                continue;
            };
            let cost = (
                self.topology.exits_on((self.block.block, target.block)),
                start_end,
            );
            if cost < best {
                let entry = &mut scratch.entries[idx];
                if entry.0 != generation || cost < entry.1 {
                    *entry = (generation, cost);
                    scratch
                        .queue
                        .push(Reverse((cost.0, cost.1, idx, target.block, target.start)));
                }
            }
        }

        while let Some(Reverse((exits, steps, block_idx, block, start))) = scratch.queue.pop() {
            if (exits, steps) >= best {
                break;
            }
            let prior = scratch.entries[block_idx];
            if prior.0 == generation && (exits, steps) > prior.1 {
                continue;
            }
            let domain = &self.ranges.block_domains[block_idx];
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
            if has_range_transfers {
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
            }
            for edge in range.edge_connectors.iter().filter(|e| e.source == block) {
                let Some((idx, target)) = find_block_domain(self.ranges, edge.target) else {
                    continue;
                };
                let cost = (exits + self.topology.exits_on((block, target.block)), end);
                if cost < best {
                    let entry = &mut scratch.entries[idx];
                    if entry.0 != generation || cost < entry.1 {
                        *entry = (generation, cost);
                        scratch.queue.push(Reverse((
                            cost.0,
                            cost.1,
                            idx,
                            target.block,
                            target.start,
                        )));
                    }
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
            scratch: RefCell::new(DistanceScratch::default()),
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

    #[test]
    fn scratch_reuse_across_queries_and_edge_transfers_match_shortest_path() {
        let b0 = SelectedBlockId(0);
        let b1 = SelectedBlockId(1);
        let b2 = SelectedBlockId(2);
        let domains = vec![
            BlockPointDomain {
                block: b0,
                source_block: BlockId::new(1).unwrap(),
                start: LiveRangePoint(0),
                end: LiveRangePoint(10),
            },
            BlockPointDomain {
                block: b1,
                source_block: BlockId::new(2).unwrap(),
                start: LiveRangePoint(10),
                end: LiveRangePoint(20),
            },
            BlockPointDomain {
                block: b2,
                source_block: BlockId::new(3).unwrap(),
                start: LiveRangePoint(20),
                end: LiveRangePoint(30),
            },
        ];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: domains.clone(),
            virtual_registers: vec![],
            tied_pairs: vec![],
            edge_transfers: vec![selected_instructions::EdgeRegisterTransfer {
                source: b1,
                target: b2,
                psi_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                argument: VirtualRegisterId(2),
                parameter: VirtualRegisterId(3),
                class: RegisterClassId(0),
            }],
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
            block: domains[1],
            point: LiveRangePoint(14),
            scratch: RefCell::new(DistanceScratch::default()),
        };
        let occurrence = |point, access| VirtualOccurrence {
            point: LiveRangePoint(point),
            position: LivenessPosition(point),
            instruction: SelectedInstructionId(point),
            operand: 0,
            access,
        };
        // First query populates Dijkstra scratch across b1 -> b0 (steps=6+1=7) vs b1 -> b2 (steps=6+9=15).
        let range_a = VirtualLiveRange {
            virtual_register: VirtualRegisterId(1),
            class: RegisterClassId(0),
            occurrences: vec![
                occurrence(1, RegisterOperandAccess::Use),
                occurrence(29, RegisterOperandAccess::Use),
            ],
            fixed_constraints: vec![],
            fragments: vec![LiveRangeFragment {
                block: b1,
                start: LiveRangePoint(10),
                end: LiveRangePoint(20),
            }],
            edge_connectors: vec![
                LiveRangeEdgeConnector {
                    source: b1,
                    target: b0,
                    terminator: SelectedInstructionId(19),
                    polarity_ordinal: 0,
                    psi_edge: None,
                },
                LiveRangeEdgeConnector {
                    source: b1,
                    target: b2,
                    terminator: SelectedInstructionId(19),
                    polarity_ordinal: 1,
                    psi_edge: None,
                },
            ],
        };
        assert_eq!(site.distance(&range_a), Some((0, 7)));

        // Second query reuses generation-stamped scratch on the same PressureSite and hits edge transfer at end of b1 (steps=6).
        let range_b = VirtualLiveRange {
            virtual_register: VirtualRegisterId(2),
            class: RegisterClassId(0),
            occurrences: vec![occurrence(29, RegisterOperandAccess::Use)],
            fixed_constraints: vec![],
            fragments: vec![LiveRangeFragment {
                block: b1,
                start: LiveRangePoint(10),
                end: LiveRangePoint(20),
            }],
            edge_connectors: vec![LiveRangeEdgeConnector {
                source: b1,
                target: b2,
                terminator: SelectedInstructionId(19),
                polarity_ordinal: 0,
                psi_edge: None,
            }],
        };
        assert_eq!(site.distance(&range_b), Some((0, 6)));

        // Third query only reaches b2 (steps=15), verifying b0 from query 1 did not leak.
        let range_c = VirtualLiveRange {
            virtual_register: VirtualRegisterId(4),
            class: RegisterClassId(0),
            occurrences: vec![occurrence(29, RegisterOperandAccess::Use)],
            fixed_constraints: vec![],
            fragments: vec![LiveRangeFragment {
                block: b1,
                start: LiveRangePoint(10),
                end: LiveRangePoint(20),
            }],
            edge_connectors: vec![LiveRangeEdgeConnector {
                source: b1,
                target: b2,
                terminator: SelectedInstructionId(19),
                polarity_ordinal: 0,
                psi_edge: None,
            }],
        };
        assert_eq!(site.distance(&range_c), Some((0, 15)));
    }
}
