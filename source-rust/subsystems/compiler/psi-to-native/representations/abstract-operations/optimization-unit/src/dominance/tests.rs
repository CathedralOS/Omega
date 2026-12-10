use super::*;
use crate::dominators;
use std::collections::{BTreeMap, BTreeSet};

fn block(position: usize) -> BlockId {
    BlockId::new(101 + position as u64 * 3).unwrap()
}

fn direct_sets(
    entry: BlockId,
    blocks: &[BlockId],
    predecessors: &BTreeMap<BlockId, BTreeSet<BlockId>>,
) -> BTreeMap<BlockId, BTreeSet<BlockId>> {
    let all: BTreeSet<_> = blocks.iter().copied().collect();
    let mut result: BTreeMap<_, _> = all
        .iter()
        .map(|&block| {
            (
                block,
                if block == entry {
                    BTreeSet::from([entry])
                } else {
                    all.clone()
                },
            )
        })
        .collect();
    loop {
        let mut changed = false;
        for &block in all.iter().filter(|&&block| block != entry) {
            let incoming = &predecessors[&block];
            let mut next = incoming
                .first()
                .map_or_else(BTreeSet::new, |first| result[first].clone());
            for predecessor in incoming.iter().skip(1) {
                next = next.intersection(&result[predecessor]).copied().collect();
            }
            next.insert(block);
            if result[&block] != next {
                result.insert(block, next);
                changed = true;
            }
        }
        if !changed {
            return result;
        }
    }
}

#[test]
fn packed_membership_matches_full_sets_for_every_small_graph() {
    for count in 1usize..=4 {
        let blocks: Vec<_> = (0..count).map(block).collect();
        for edges in 0..1usize << (count * count) {
            let mut predecessors: BTreeMap<_, BTreeSet<_>> = blocks
                .iter()
                .map(|&block| (block, BTreeSet::new()))
                .collect();
            for source in 0..count {
                for target in 0..count {
                    if edges & (1 << (source * count + target)) != 0 {
                        predecessors
                            .get_mut(&blocks[target])
                            .unwrap()
                            .insert(blocks[source]);
                    }
                }
            }
            // An absent entry is intentional too: the old equations do not
            // impose reachability or invent a root for disconnected graphs.
            for entry in blocks.iter().copied().chain([block(count)]) {
                let expected = direct_sets(entry, &blocks, &predecessors);
                let packed = dominators(
                    entry,
                    blocks.iter().copied().rev().chain(blocks.iter().copied()),
                    |block| {
                        predecessors
                            .get(&block)
                            .map(|set| set.iter().copied().collect())
                    },
                );
                for target in &blocks {
                    let actual = packed.get(target).unwrap();
                    for source in &blocks {
                        assert_eq!(
                            actual.contains(source),
                            expected[target].contains(source),
                            "graph {count}/{edges}, entry {entry:?}, {source:?}->{target:?}"
                        );
                    }
                    assert!(!actual.contains(&block(count)));
                }
                assert!(packed.get(&block(count)).is_none());
            }
        }
    }
    let empty = dominators(block(0), std::iter::empty(), |_| None);
    assert!(empty.get(&block(0)).is_none());
    let ignored = BTreeMap::from([
        (block(0), BTreeSet::from([block(9)])),
        (block(8), BTreeSet::from([block(9)])),
    ]);
    assert!(
        dominators(block(0), [block(0), block(0)].into_iter(), |block| {
            ignored.get(&block).map(|set| set.iter().copied().collect())
        })
        .get(&block(0))
        .unwrap()
        .contains(&block(0))
    );
}

#[test]
fn reversed_chains_keep_exact_membership_across_word_boundaries() {
    for count in [63usize, 64, 65, 8192] {
        let blocks: Vec<_> = (0..count).map(block).collect();
        let predecessors: BTreeMap<_, _> = blocks
            .iter()
            .enumerate()
            .map(|(position, &block)| {
                (
                    block,
                    blocks.get(position + 1).copied().into_iter().collect(),
                )
            })
            .collect();
        let packed = dominators(blocks[count - 1], blocks.iter().copied(), |block| {
            predecessors
                .get(&block)
                .map(|set: &BTreeSet<BlockId>| set.iter().copied().collect())
        });
        assert_eq!(packed.blocks.len(), count);
        assert_eq!(packed.word_count, count.div_ceil(64));
        assert_eq!(packed.rows.len(), count * count.div_ceil(64));
        for position in 0..count {
            let set = packed.get(&blocks[position]).unwrap();
            assert!(set.contains(&blocks[position]));
            assert!(set.contains(&blocks[count - 1]));
            if position > 0 {
                assert!(!set.contains(&blocks[position - 1]));
            }
            if count <= 65 {
                for (member_position, member) in blocks.iter().enumerate() {
                    assert_eq!(set.contains(member), member_position >= position);
                }
            }
        }
        if !count.is_multiple_of(64) {
            assert!(
                packed
                    .rows
                    .chunks_exact(packed.word_count)
                    .all(|row| row.last().unwrap() >> (count % 64) == 0)
            );
        }
    }
}
