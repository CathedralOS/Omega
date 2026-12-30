// Differential tests compare the bitset sweep with independent fragment-pair checks.

use super::*;
use selected_instructions::{LiveRangePoint, LiveRangeSlice, VirtualRegisterId};

fn pack(
    items: Vec<(u32, Vec<LiveRangeFragment>)>,
) -> (Vec<VirtualLiveRange>, Vec<LiveRangeFragment>) {
    let mut rows = Vec::with_capacity(items.len());
    let mut slab = Vec::new();
    for (id, fragments) in items {
        let start = slab.len();
        slab.extend(fragments);
        rows.push(VirtualLiveRange {
            virtual_register: VirtualRegisterId(id),
            class: register_model::RegisterClassId(0),
            occurrences: LiveRangeSlice::EMPTY,
            fixed_constraints: LiveRangeSlice::EMPTY,
            fragments: LiveRangeSlice::from_parts(start, slab.len() - start),
            edge_connectors: LiveRangeSlice::EMPTY,
        });
    }
    (rows, slab)
}

fn expected(rows: &[VirtualLiveRange], slab: &[LiveRangeFragment]) -> Vec<VirtualInterference> {
    let mut pairs = Vec::new();
    for (lower, left) in rows.iter().enumerate() {
        for right in rows.iter().skip(lower + 1) {
            if slab[left.fragments.as_range()].iter().any(|left| {
                left.start < left.end
                    && slab[right.fragments.as_range()].iter().any(|right| {
                        right.start < right.end
                            && left.block == right.block
                            && left.start < right.end
                            && right.start < left.end
                    })
            }) {
                pairs.push(VirtualInterference {
                    lower: left.virtual_register,
                    higher: right.virtual_register,
                });
            }
        }
    }
    pairs.sort_unstable();
    pairs.dedup();
    pairs
}

#[test]
fn sweep_matches_every_row_pair() {
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut next = |bound: u32| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % u64::from(bound)) as u32
    };
    for _ in 0..200 {
        let items = (0..next(24) + 1)
            .map(|row| {
                let fragments = (0..next(5))
                    .map(|_| {
                        let start = next(40);
                        LiveRangeFragment {
                            block: SelectedBlockId(next(3) * 100_003),
                            start: LiveRangePoint(start),
                            end: LiveRangePoint(start + next(12)),
                        }
                    })
                    .collect::<Vec<_>>();
                (row * 100_003, fragments)
            })
            .collect::<Vec<_>>();
        let (rows, slab) = pack(items);
        assert_eq!(
            interference(&rows, &slab).iter().collect::<Vec<_>>(),
            expected(&rows, &slab)
        );
        let mut dense_slab = slab.clone();
        for fragment in &mut dense_slab {
            fragment.block.0 %= 3;
        }
        assert_eq!(
            interference(&rows, &dense_slab).iter().collect::<Vec<_>>(),
            expected(&rows, &dense_slab)
        );
        let reversed = rows.into_iter().rev().collect::<Vec<_>>();
        assert_eq!(
            interference(&reversed, &slab).iter().collect::<Vec<_>>(),
            expected(&reversed, &slab)
        );
    }
    let fragments = vec![
        LiveRangeFragment {
            block: SelectedBlockId(u32::MAX),
            start: LiveRangePoint(0),
            end: LiveRangePoint(10),
        };
        128
    ];
    let (rows, slab) = pack(vec![
        (u32::MAX, fragments.clone()),
        (0, fragments.clone()),
        (u32::MAX, fragments),
        (9, Vec::new()),
    ]);
    assert_eq!(
        interference(&rows, &slab).iter().collect::<Vec<_>>(),
        expected(&rows, &slab)
    );
    assert!(interference(&[], &[]).is_empty());
}

#[test]
fn bitset_domains_match_every_row_pair() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |bound: u32| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % u64::from(bound)) as u32
    };
    let domains = (0..5u32)
        .map(|b| BlockPointDomain {
            block: SelectedBlockId(b),
            source_block: semantic_vocabulary::BlockId::new(u64::from(b) + 1).unwrap(),
            start: LiveRangePoint(b * 40),
            end: LiveRangePoint((b + 1) * 40),
        })
        .collect::<Vec<_>>();
    for _ in 0..40 {
        let num_rows = 70 + next(30);
        let items = (0..num_rows)
            .map(|row| {
                let mut fragments = Vec::new();
                for domain in &domains {
                    let kind = next(4);
                    if kind == 0 {
                        fragments.push(LiveRangeFragment {
                            block: domain.block,
                            start: domain.start,
                            end: domain.end,
                        });
                    } else if kind == 1 {
                        let off = next(30);
                        let len = next(15);
                        fragments.push(LiveRangeFragment {
                            block: domain.block,
                            start: LiveRangePoint(domain.start.0 + off),
                            end: LiveRangePoint((domain.start.0 + off + len).min(domain.end.0)),
                        });
                    }
                }
                (row * 3 + 1, fragments)
            })
            .collect::<Vec<_>>();
        let (rows, slab) = pack(items);
        assert_eq!(
            InterferenceScratch::default()
                .compute(&rows, &slab)
                .iter()
                .collect::<Vec<_>>(),
            expected(&rows, &slab)
        );
        let reversed = rows.into_iter().rev().collect::<Vec<_>>();
        assert_eq!(
            InterferenceScratch::default()
                .compute(&reversed, &slab)
                .iter()
                .collect::<Vec<_>>(),
            expected(&reversed, &slab)
        );
    }
}

#[test]
fn popcount_matches_materialized_and_independent_cfg_overlaps() {
    use super::super::scalar::{ScalarBlock, ScalarInstruction, compute_scalar_ranges};
    use semantic_vocabulary::{BlockId, MachineId, ValueId};
    let block = |id| BlockId::new(id).unwrap();
    let value = |id| ValueId::new(id).unwrap();
    let mut scratch = InterferenceScratch::default();
    // 1 -> 3 is critical. The loop adds the critical backedge 3 -> 2.
    // Live-through parameters overlap in multiple blocks. A dying input
    // at the call has exactly the same end point as the result's start.
    for (parameters, backedge) in [(130, true), (3, false), (64, true), (1, false)] {
        let live: Vec<_> = (1..=parameters).map(value).collect();
        let argument = value(parameters + 1);
        let result = value(parameters + 2);
        let blocks = [
            ScalarBlock {
                source: block(1),
                parameters: live.clone(),
                instructions: vec![
                    ScalarInstruction {
                        reads: vec![],
                        write: Some(argument),
                        call: false,
                    },
                    ScalarInstruction {
                        reads: vec![argument],
                        write: Some(result),
                        call: true,
                    },
                ],
                successors: vec![block(2), block(3)],
            },
            ScalarBlock {
                source: block(2),
                parameters: vec![],
                instructions: vec![ScalarInstruction {
                    reads: vec![result],
                    write: None,
                    call: false,
                }],
                successors: vec![block(3)],
            },
            ScalarBlock {
                source: block(3),
                parameters: vec![],
                instructions: vec![ScalarInstruction {
                    reads: live,
                    write: None,
                    call: false,
                }],
                successors: if backedge {
                    vec![block(2), block(4)]
                } else {
                    vec![block(4)]
                },
            },
            ScalarBlock {
                source: block(4),
                parameters: vec![],
                instructions: vec![],
                successors: vec![],
            },
        ];
        let ranges = compute_scalar_ranges(
            MachineId::new(1).unwrap(),
            &blocks,
            register_model::RegisterClassId(0),
        )
        .unwrap()
        .ranges;
        let rows = &ranges.virtual_registers;
        let fragments = &ranges.virtual_fragments;
        scratch.sweep(rows, fragments, false);
        let graph = scratch.view(rows);
        let reference = expected(rows, fragments);
        assert_eq!(graph.pair_count(), ranges.interference.len());
        assert_eq!(graph.pair_count(), reference.len());
        assert_eq!(graph.iter().collect::<Vec<_>>(), reference);
        assert!(reference.iter().all(|&edge| graph.contains(edge)));
        assert!(!graph.contains(VirtualInterference {
            lower: VirtualRegisterId(parameters as u32),
            higher: VirtualRegisterId(parameters as u32 + 1),
        }));
    }
}
