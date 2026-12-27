// Exhaustive small-graph equivalence and CSR validation tests for `block_order`.

use super::ordered_blocks;

fn original_order(outgoing: &[Vec<usize>], entry: usize) -> Option<Vec<usize>> {
    let mut visited = vec![false; outgoing.len()];
    let mut pending = vec![(entry, false)];
    let mut postorder = Vec::new();
    while let Some((block, expanded)) = pending.pop() {
        if expanded {
            postorder.push(block);
            continue;
        }
        if *visited.get(block)? {
            continue;
        }
        visited[block] = true;
        pending.push((block, true));
        pending.extend(outgoing[block].iter().rev().map(|target| (*target, false)));
    }
    if postorder.len() != outgoing.len() {
        return None;
    }
    postorder.reverse();
    let mut order = vec![entry];
    while order.len() < outgoing.len() {
        let next = (0..outgoing.len())
            .find(|index| {
                !order.contains(index)
                    && outgoing.iter().enumerate().all(|(predecessor, targets)| {
                        !targets.contains(index) || order.contains(&predecessor)
                    })
            })
            .or_else(|| {
                postorder
                    .iter()
                    .copied()
                    .find(|index| !order.contains(index))
            })?;
        order.push(next);
    }
    Some(order)
}

#[test]
fn ready_blocks_match_original_order_for_all_small_graphs() {
    for count in 1..=4 {
        for edges in 0u32..(1 << (count * count)) {
            let mut outgoing = vec![Vec::new(); count];
            for (from, targets) in outgoing.iter_mut().enumerate() {
                for to in 0..count {
                    if edges & (1 << (from * count + to)) != 0 {
                        targets.push(to);
                    }
                }
            }
            for entry in 0..count {
                assert_eq!(
                    ordered_blocks(&outgoing, entry),
                    original_order(&outgoing, entry),
                    "entry={entry}, outgoing={outgoing:?}"
                );
            }
            for targets in &mut outgoing {
                targets.reverse();
                if let Some(first) = targets.first().copied() {
                    targets.push(first);
                }
            }
            for entry in 0..count {
                assert_eq!(
                    ordered_blocks(&outgoing, entry),
                    original_order(&outgoing, entry),
                    "entry={entry}, outgoing={outgoing:?}"
                );
            }
        }
    }
    assert_eq!(ordered_blocks(&[], 0), None);
    assert_eq!(ordered_blocks(&[vec![1]], 0), None);
    assert_eq!(ordered_blocks(&[vec![]], 1), None);
}

#[test]
fn ready_blocks_preserve_a_long_reverse_chain() {
    let count: usize = 8192;
    let outgoing: Vec<_> = (0..count)
        .map(|position| position.checked_sub(1).into_iter().collect())
        .collect();
    assert_eq!(
        ordered_blocks(&outgoing, count - 1),
        Some((0..count).rev().collect())
    );
}

#[test]
fn ordered_blocks_csr_rejects_malformed_csr_and_matches_valid_graphs() {
    // Valid diamond: 0 -> {2, 1}, 1 -> {3}, 2 -> {3}, 3 -> {}.
    assert_eq!(
        super::ordered_blocks_csr(4, &[0, 2, 3, 4, 4], &[2, 1, 3, 3], 0),
        Some(vec![0, 1, 2, 3])
    );
    // Reject wrong offset length, trailing length mismatch, non-monotonic offsets, and OOB target.
    assert_eq!(super::ordered_blocks_csr(2, &[0, 1], &[1], 0), None);
    assert_eq!(super::ordered_blocks_csr(2, &[0, 1, 2], &[1], 0), None);
    assert_eq!(super::ordered_blocks_csr(2, &[2, 1, 2], &[1, 0], 0), None);
    assert_eq!(super::ordered_blocks_csr(2, &[0, 1, 1], &[2], 0), None);
}

#[test]
fn scratch_rewinds_after_a_giant_function() {
    let mut scratch = super::BlockScratch::default();
    let hot_words = (256 * 1024) / size_of::<u32>();
    scratch.words.resize(hot_words + 1, 99);
    scratch.reset();
    assert!(scratch.words.is_empty());
    assert!(scratch.words.bytes() <= crate::graph_scratch::SCRATCH_BYTES);
    super::order_in(
        2,
        &[0, 1, 1],
        &[1],
        0,
        scratch.words.zeroed(6),
        &mut scratch.traversal,
    )
    .unwrap();
    assert_eq!(&*scratch.traversal.order, &[0, 1]);
}

#[test]
fn reused_traversal_forgets_cycles_and_preserves_inverse_positions() {
    let mut scratch = super::BlockScratch::default();
    super::order_in(
        3,
        &[0, 1, 2, 3],
        &[2, 0, 1],
        0,
        scratch.words.zeroed(9),
        &mut scratch.traversal,
    )
    .unwrap();
    assert_eq!(&*scratch.traversal.order, &[0, 2, 1]);
    let storage = scratch.traversal.order.as_ptr();
    scratch.reset();
    super::order_in(
        2,
        &[0, 1, 1],
        &[1],
        0,
        scratch.words.zeroed(6),
        &mut scratch.traversal,
    )
    .unwrap();
    assert_eq!(&*scratch.traversal.order, &[0, 1]);
    assert_eq!(&*scratch.traversal.positions, &[0, 1]);
    assert_eq!(scratch.traversal.order.as_ptr(), storage);
}
