// Support submodule for `runtime_spill::recovery`: computes loop-local Belady/MIN
// next-use distances `(exits, steps)` from a failed register's deepest loop definition.
use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

use selected_instructions::{
    BlockPointDomain, EdgeRegisterTransfer, FunctionLiveRanges, LiveRangeEdgeConnector,
    LiveRangePoint, SelectedBlockId, VirtualLiveRange, VirtualOccurrence, VirtualRegisterId,
};

const BINARY_SEARCH_THRESHOLD: usize = 16;

#[derive(Default)]
struct DistanceScratch {
    generation: u32, // Monotonic stamp so `reset()` avoids O(block_count) clears between queries on the same `PressureSite`.
    entries: Vec<(u32, (u32, u64))>, // Per-block `(generation, (exits, steps))` best known Dijkstra distance.
    queue: BinaryHeap<Reverse<(u32, u64, usize, SelectedBlockId, LiveRangePoint)>>, // Min-heap ordered by `(exits, steps)`.
    transfers_indexed: bool, // Lazily builds `transfers_by_argument` on the first query that reaches a block end.
    transfers_by_argument: Vec<(VirtualRegisterId, SelectedBlockId, SelectedBlockId)>, // Sorted by `(argument, source)` for `partition_point` lookup.
    sorted_connectors: Vec<(SelectedBlockId, SelectedBlockId)>, // Scratch buffer used when a range's `edge_connectors` exceed `BINARY_SEARCH_THRESHOLD` and are unsorted.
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

    fn ensure_transfers(&mut self, edge_transfers: &[EdgeRegisterTransfer]) {
        if self.transfers_indexed {
            return;
        }
        self.transfers_indexed = true;
        if edge_transfers.is_empty() {
            return;
        }
        self.transfers_by_argument.reserve(edge_transfers.len());
        self.transfers_by_argument.extend(
            edge_transfers
                .iter()
                .map(|transfer| (transfer.argument, transfer.source, transfer.target)),
        );
        if !self
            .transfers_by_argument
            .is_sorted_by_key(|&(argument, source, _)| (argument, source))
        {
            self.transfers_by_argument
                .sort_unstable_by_key(|&(argument, source, _)| (argument, source));
        }
    }

    fn transfers_for(
        &self,
        argument: VirtualRegisterId,
        source: SelectedBlockId,
    ) -> &[(VirtualRegisterId, SelectedBlockId, SelectedBlockId)] {
        if self.transfers_by_argument.is_empty() {
            return &[];
        }
        let start = self
            .transfers_by_argument
            .partition_point(|&(reg, blk, _)| (reg, blk) < (argument, source));
        let len = self.transfers_by_argument[start..]
            .partition_point(|&(reg, blk, _)| (reg, blk) == (argument, source));
        &self.transfers_by_argument[start..start + len]
    }
}

fn first_occurrence_in_span(
    occurrences: &[VirtualOccurrence],
    sorted: bool,
    start: LiveRangePoint,
    end: LiveRangePoint,
    site_point: LiveRangePoint,
    at_site_start: bool,
) -> Option<&VirtualOccurrence> {
    if sorted {
        let mut cursor = occurrences.partition_point(|occurrence| occurrence.point < start);
        let mut chosen: Option<&VirtualOccurrence> = None;
        while let Some(occurrence) = occurrences.get(cursor) {
            if occurrence.point >= end {
                break;
            }
            if !at_site_start || occurrence.point != site_point || occurrence.access.reads() {
                match chosen {
                    None => chosen = Some(occurrence),
                    Some(previous) if occurrence.point == previous.point => {
                        if occurrence.access.reads() && !previous.access.reads() {
                            chosen = Some(occurrence);
                        }
                    }
                    Some(_) => break,
                }
            }
            cursor += 1;
        }
        chosen
    } else {
        occurrences
            .iter()
            .filter(|occurrence| occurrence.point >= start && occurrence.point < end)
            .filter(|occurrence| {
                !at_site_start || occurrence.point != site_point || occurrence.access.reads()
            })
            .min_by_key(|occurrence| (occurrence.point, !occurrence.access.reads()))
    }
}

enum ConnectorLookup<'a> {
    Linear(&'a [LiveRangeEdgeConnector]),
    SortedSlice(&'a [LiveRangeEdgeConnector]),
    SortedScratch,
}

impl<'a> ConnectorLookup<'a> {
    fn for_each_target(
        &self,
        scratch_connectors: &[(SelectedBlockId, SelectedBlockId)],
        source: SelectedBlockId,
        mut visit: impl FnMut(SelectedBlockId),
    ) {
        match *self {
            Self::Linear(connectors) => {
                for edge in connectors {
                    if edge.source == source {
                        visit(edge.target);
                    }
                }
            }
            Self::SortedSlice(connectors) => {
                let mut cursor = connectors.partition_point(|edge| edge.source < source);
                while let Some(edge) = connectors.get(cursor) {
                    if edge.source != source {
                        break;
                    }
                    visit(edge.target);
                    cursor += 1;
                }
            }
            Self::SortedScratch => {
                let mut cursor = scratch_connectors.partition_point(|&(blk, _)| blk < source);
                while let Some(&(blk, target)) = scratch_connectors.get(cursor) {
                    if blk != source {
                        break;
                    }
                    visit(target);
                    cursor += 1;
                }
            }
        }
    }
}

pub(super) struct PressureSite<'a> {
    ranges: &'a FunctionLiveRanges, // Function live ranges being queried.
    topology: &'a super::candidates::LoopTopology, // Loop depths and sorted exit edges for lexicographic exit weighting.
    pub(super) block: BlockPointDomain, // Block containing the failed register's deepest loop definition.
    point: LiveRangePoint,              // Live-range point of that deepest loop definition.
    scratch: RefCell<DistanceScratch>, // Reusable generation-stamped Dijkstra state across candidate queries.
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
        let occurrences_sorted = range.occurrences.len() > BINARY_SEARCH_THRESHOLD
            && range.occurrences.is_sorted_by_key(|o| o.point);
        if let Some(occ) = first_occurrence_in_span(
            &range.occurrences,
            occurrences_sorted,
            self.point,
            start_domain.end,
            self.point,
            true,
        ) {
            if occ.access.reads() {
                best = (0, u64::from(occ.point.0 - self.point.0));
            }
            return Some(best);
        }
        let start_end = u64::from(start_domain.end.0 - self.point.0);
        let mut scratch = self.scratch.borrow_mut();
        if !self.ranges.edge_transfers.is_empty() {
            scratch.ensure_transfers(&self.ranges.edge_transfers);
            for &(_, _, target) in scratch.transfers_for(range.virtual_register, self.block.block) {
                best = best.min((
                    self.topology.exits_on((self.block.block, target)),
                    start_end,
                ));
            }
        }
        let connectors = if range.edge_connectors.len() <= BINARY_SEARCH_THRESHOLD {
            ConnectorLookup::Linear(&range.edge_connectors)
        } else if range.edge_connectors.is_sorted_by_key(|e| e.source) {
            ConnectorLookup::SortedSlice(&range.edge_connectors)
        } else {
            scratch.sorted_connectors.clear();
            scratch
                .sorted_connectors
                .extend(range.edge_connectors.iter().map(|e| (e.source, e.target)));
            scratch.sorted_connectors.sort_unstable_by_key(|&(s, _)| s);
            ConnectorLookup::SortedScratch
        };
        let mut has_start_connector = false;
        connectors.for_each_target(&scratch.sorted_connectors, self.block.block, |_| {
            has_start_connector = true;
        });
        if !has_start_connector {
            return Some(best);
        }

        let generation = scratch.reset(self.ranges.block_domains.len());
        let DistanceScratch {
            entries,
            queue,
            transfers_by_argument,
            sorted_connectors,
            ..
        } = &mut *scratch;
        let has_range_transfers = !transfers_by_argument.is_empty();
        connectors.for_each_target(sorted_connectors, self.block.block, |edge_target| {
            let Some((idx, target)) = find_block_domain(self.ranges, edge_target) else {
                return;
            };
            let cost = (
                self.topology.exits_on((self.block.block, target.block)),
                start_end,
            );
            if cost < best {
                let entry = &mut entries[idx];
                if entry.0 != generation || cost < entry.1 {
                    *entry = (generation, cost);
                    queue.push(Reverse((cost.0, cost.1, idx, target.block, target.start)));
                }
            }
        });

        while let Some(Reverse((exits, steps, block_idx, block, start))) = queue.pop() {
            if (exits, steps) >= best {
                break;
            }
            let prior = entries[block_idx];
            if prior.0 == generation && (exits, steps) > prior.1 {
                continue;
            }
            let domain = &self.ranges.block_domains[block_idx];
            let at_site_start = block == self.block.block && steps == 0;
            if let Some(occ) = first_occurrence_in_span(
                &range.occurrences,
                occurrences_sorted,
                start,
                domain.end,
                self.point,
                at_site_start,
            ) {
                if occ.access.reads() {
                    best = best.min((exits, steps + u64::from(occ.point.0 - start.0)));
                }
                continue;
            }
            let end = steps + u64::from(domain.end.0 - start.0);
            if has_range_transfers {
                let t_start = transfers_by_argument
                    .partition_point(|&(reg, blk, _)| (reg, blk) < (range.virtual_register, block));
                let mut cursor = t_start;
                while let Some(&(reg, blk, target)) = transfers_by_argument.get(cursor) {
                    if reg != range.virtual_register || blk != block {
                        break;
                    }
                    best = best.min((exits + self.topology.exits_on((block, target)), end));
                    cursor += 1;
                }
            }
            connectors.for_each_target(sorted_connectors, block, |edge_target| {
                let Some((idx, target)) = find_block_domain(self.ranges, edge_target) else {
                    return;
                };
                let cost = (exits + self.topology.exits_on((block, target.block)), end);
                if cost < best {
                    let entry = &mut entries[idx];
                    if entry.0 != generation || cost < entry.1 {
                        *entry = (generation, cost);
                        queue.push(Reverse((cost.0, cost.1, idx, target.block, target.start)));
                    }
                }
            });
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

    #[test]
    fn indexed_occurrences_connectors_and_transfers_match_above_binary_search_threshold() {
        let block_count = 24u32;
        let domains: Vec<BlockPointDomain> = (0..block_count)
            .map(|b| BlockPointDomain {
                block: SelectedBlockId(b),
                source_block: BlockId::new(u64::from(b + 1)).unwrap(),
                start: LiveRangePoint(b * 10),
                end: LiveRangePoint((b + 1) * 10),
            })
            .collect();
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: domains.clone(),
            virtual_registers: vec![],
            tied_pairs: vec![],
            edge_transfers: (0..20u32)
                .rev()
                .map(|i| selected_instructions::EdgeRegisterTransfer {
                    source: SelectedBlockId(i + 1),
                    target: SelectedBlockId(i + 2),
                    psi_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    argument: VirtualRegisterId(if i == 19 { 7 } else { 99 }),
                    parameter: VirtualRegisterId(100),
                    class: RegisterClassId(0),
                })
                .collect(),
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
            block: domains[0],
            point: LiveRangePoint(4),
            scratch: RefCell::new(DistanceScratch::default()),
        };
        let occurrence = |point, access| VirtualOccurrence {
            point: LiveRangePoint(point),
            position: LivenessPosition(point),
            instruction: SelectedInstructionId(point),
            operand: 0,
            access,
        };
        // Unsorted >16 connectors forming chain b0 -> b1 -> ... -> b20, plus >16 sorted occurrences
        // where block 18 has BOTH Def and Use at point 183 (Use must win at same point!).
        let mut connectors: Vec<LiveRangeEdgeConnector> = (0..20u32)
            .rev()
            .map(|b| LiveRangeEdgeConnector {
                source: SelectedBlockId(b),
                target: SelectedBlockId(b + 1),
                terminator: SelectedInstructionId(b * 10 + 9),
                polarity_ordinal: 0,
                psi_edge: None,
            })
            .collect();
        let mut occs: Vec<VirtualOccurrence> = (0..17u32)
            .map(|k| occurrence(210 + k, RegisterOperandAccess::Use))
            .collect();
        occs.insert(0, occurrence(183, RegisterOperandAccess::Def));
        occs.insert(1, occurrence(183, RegisterOperandAccess::Use));
        let range = VirtualLiveRange {
            virtual_register: VirtualRegisterId(7),
            class: RegisterClassId(0),
            occurrences: occs,
            fixed_constraints: vec![],
            fragments: vec![LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(0),
                end: LiveRangePoint(10),
            }],
            edge_connectors: connectors.clone(),
        };
        // From point 4 in b0: 6 steps to b1, 17*10=170 steps through b1..b17, +3 steps into b18 = 179.
        assert_eq!(site.distance(&range), Some((0, 179)));

        // Sorted >16 connectors hitting edge transfer at end of b20 (steps = 6 + 20*10 = 206).
        connectors.sort_by_key(|e| e.source);
        let range_transfer = VirtualLiveRange {
            virtual_register: VirtualRegisterId(7),
            class: RegisterClassId(0),
            occurrences: vec![],
            fixed_constraints: vec![],
            fragments: vec![LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(0),
                end: LiveRangePoint(10),
            }],
            edge_connectors: connectors,
        };
        assert_eq!(site.distance(&range_transfer), Some((0, 206)));
    }
}
