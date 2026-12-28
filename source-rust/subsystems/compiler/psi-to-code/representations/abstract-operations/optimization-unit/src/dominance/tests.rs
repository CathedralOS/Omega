// Exhaustively verifies packed `DominatorSets` against direct fixed-point sets on small graphs and across 64-bit word boundaries.

use super::*;
use crate::dominators;

fn block(position: usize) -> BlockId {
    BlockId::new(101 + position as u64 * 3).unwrap()
}

fn sorted_insert(values: &mut Vec<BlockId>, value: BlockId) {
    if let Err(slot) = values.binary_search(&value) {
        values.insert(slot, value);
    }
}

fn sorted_intersect(left: &[BlockId], right: &[BlockId]) -> Vec<BlockId> {
    let mut output_block_ids = Vec::with_capacity(left.len().min(right.len()));
    let mut i = 0;
    let mut j = 0;
    while i < left.len() && j < right.len() {
        match left[i].cmp(&right[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                output_block_ids.push(left[i]);
                i += 1;
                j += 1;
            }
        }
    }
    output_block_ids
}

fn direct_sets(
    entry: BlockId,
    blocks: &[BlockId],
    predecessors: &[(BlockId, Vec<BlockId>)],
) -> Vec<(BlockId, Vec<BlockId>)> {
    let mut all = blocks.to_vec();
    all.sort_unstable();
    all.dedup();
    let mut result: Vec<(BlockId, Vec<BlockId>)> = all
        .iter()
        .map(|&block| {
            (
                block,
                if block == entry {
                    vec![entry]
                } else {
                    all.clone()
                },
            )
        })
        .collect();
    let find_set = |rows: &[(BlockId, Vec<BlockId>)], target: BlockId| -> usize {
        rows.binary_search_by_key(&target, |&(block, _)| block)
            .unwrap()
    };
    loop {
        let mut changed = false;
        for &block in all.iter().filter(|&&block| block != entry) {
            let incoming = &predecessors[find_set(predecessors, block)].1;
            let mut next = incoming.first().map_or_else(Vec::new, |&first| {
                result[find_set(&result, first)].1.clone()
            });
            for &predecessor in incoming.iter().skip(1) {
                next = sorted_intersect(&next, &result[find_set(&result, predecessor)].1);
            }
            sorted_insert(&mut next, block);
            let slot = find_set(&result, block);
            if result[slot].1 != next {
                result[slot].1 = next;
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
            let mut predecessors: Vec<(BlockId, Vec<BlockId>)> =
                blocks.iter().map(|&block| (block, Vec::new())).collect();
            for (source, &source_block) in blocks.iter().enumerate() {
                for (target, (_, target_preds)) in predecessors.iter_mut().enumerate() {
                    if edges & (1 << (source * count + target)) != 0 {
                        sorted_insert(target_preds, source_block);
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
                    |target| {
                        predecessors
                            .binary_search_by_key(&target, |&(block, _)| block)
                            .ok()
                            .map(|slot| predecessors[slot].1.clone())
                    },
                );
                for target in &blocks {
                    let actual = packed.get(target).unwrap();
                    let expected_slot = expected
                        .binary_search_by_key(target, |&(block, _)| block)
                        .unwrap();
                    for source in &blocks {
                        assert_eq!(
                            actual.contains(source),
                            expected[expected_slot].1.binary_search(source).is_ok(),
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
    let ignored = [(block(0), vec![block(9)]), (block(8), vec![block(9)])];
    assert!(
        dominators(block(0), [block(0), block(0)].into_iter(), |target| {
            ignored
                .iter()
                .find_map(|(id, preds)| (*id == target).then(|| preds.clone()))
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
        let predecessors: Vec<(BlockId, Vec<BlockId>)> = blocks
            .iter()
            .enumerate()
            .map(|(position, &block)| {
                (
                    block,
                    blocks.get(position + 1).copied().into_iter().collect(),
                )
            })
            .collect();
        let packed = dominators(blocks[count - 1], blocks.iter().copied(), |target| {
            predecessors
                .binary_search_by_key(&target, |&(block, _)| block)
                .ok()
                .map(|slot| predecessors[slot].1.clone())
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

#[test]
fn three_word_192_block_diamond_loop_matches_dominance_invariants() {
    // 192 blocks (3 words): entry=0 -> diamond (1, 2) -> merge 3 -> chain 4..191 -> backedge 191 -> 3.
    let count = 192usize;
    let blocks: Vec<_> = (0..count).map(block).collect();
    let packed = dominators(blocks[0], blocks.iter().copied(), |target| {
        let pos = blocks.binary_search(&target).ok()?;
        let predecessors = match pos {
            0 => Vec::new(),
            1 | 2 => vec![blocks[0]],
            3 => vec![blocks[1], blocks[2], blocks[191]],
            p => vec![blocks[p - 1]],
        };
        Some(predecessors)
    });
    assert_eq!(packed.word_count, 3);
    let merge = packed.get(&blocks[3]).unwrap();
    assert!(merge.contains(&blocks[0]));
    assert!(merge.contains(&blocks[3]));
    assert!(!merge.contains(&blocks[1]));
    assert!(!merge.contains(&blocks[2]));
    let tail = packed.get(&blocks[191]).unwrap();
    assert!(tail.contains(&blocks[0]));
    assert!(tail.contains(&blocks[3]));
    assert!(tail.contains(&blocks[100]));
    assert!(tail.contains(&blocks[191]));
    assert!(!tail.contains(&blocks[1]));
    assert!(!tail.contains(&blocks[2]));
}
