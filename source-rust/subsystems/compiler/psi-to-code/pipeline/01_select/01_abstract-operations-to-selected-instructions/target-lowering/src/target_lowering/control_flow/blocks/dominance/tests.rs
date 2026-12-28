// Differential tests checking `schedule` against a reference iterative bitset dominator solver across all small graphs, reverse-numbered chains, and edge cases.

use super::schedule;
use std::collections::VecDeque;

fn original_schedule(
    incoming: &[Vec<usize>],
    outgoing: &[Vec<usize>],
    entry: usize,
) -> Option<Vec<(usize, Option<usize>)>> {
    let block_count = incoming.len();
    let mut reachable = vec![false; block_count];
    let mut reachable_count = 0usize;
    let mut pending = vec![entry];
    while let Some(position) = pending.pop() {
        if !std::mem::replace(reachable.get_mut(position)?, true) {
            reachable_count += 1;
            pending.extend(outgoing.get(position)?.iter().copied());
        }
    }
    if reachable_count != block_count {
        return None;
    }
    let mut dominators = vec![reachable; block_count];
    let mut entry_dom = vec![false; block_count];
    entry_dom[entry] = true;
    dominators[entry] = entry_dom;
    loop {
        let mut changed = false;
        for (position, predecessors) in incoming.iter().enumerate() {
            if position == entry {
                continue;
            }
            let (first, others) = predecessors.split_first()?;
            let mut current = dominators[*first].clone();
            for predecessor in others {
                for (slot, &has) in current.iter_mut().zip(&dominators[*predecessor]) {
                    *slot &= has;
                }
            }
            current[position] = true;
            if current != dominators[position] {
                dominators[position] = current;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut order = Vec::with_capacity(block_count);
    let mut visited = vec![false; block_count];
    let mut pending = VecDeque::from([entry]);
    while let Some(position) = pending.pop_front() {
        if !std::mem::replace(&mut visited[position], true) {
            order.push(position);
            pending.extend(outgoing[position].iter().copied());
        }
    }
    let dom_counts: Vec<usize> = dominators
        .iter()
        .map(|set| set.iter().filter(|&&present| present).count())
        .collect();
    order
        .into_iter()
        .map(|position| {
            if position == entry {
                Some((position, None))
            } else {
                (0..block_count)
                    .filter(|&dominator| dominator != position && dominators[position][dominator])
                    .max_by_key(|&dominator| dom_counts[dominator])
                    .map(|dominator| (position, Some(dominator)))
            }
        })
        .collect()
}

fn compare(outgoing: &[Vec<usize>], entry: usize) {
    let mut incoming = vec![Vec::new(); outgoing.len()];
    for (from, targets) in outgoing.iter().enumerate() {
        for &to in targets {
            incoming[to].push(from);
        }
    }
    assert_eq!(
        schedule(&incoming, outgoing, entry),
        original_schedule(&incoming, outgoing, entry),
        "entry={entry}, outgoing={outgoing:?}",
    );
}

#[test]
fn reverse_numbered_chain_keeps_each_immediate_parent_and_breadth_first_order() {
    let count = 8192;
    let mut outgoing = vec![Vec::new(); count];
    let mut incoming = vec![Vec::new(); count];
    for position in 1..count {
        outgoing[position].push(position - 1);
        incoming[position - 1].push(position);
    }
    let schedule = schedule(&incoming, &outgoing, count - 1).unwrap();
    assert_eq!(schedule.len(), count);
    assert!(
        schedule.into_iter().eq((0..count)
            .rev()
            .map(|position| { (position, (position != count - 1).then_some(position + 1)) }))
    );
}

#[test]
fn scheduled_dominators_match_original_sets_for_all_small_graphs_and_boundaries() {
    for count in 1..=4 {
        for mask in 0_u32..(1_u32 << (count * count)) {
            let mut outgoing = vec![Vec::new(); count];
            for (from, targets) in outgoing.iter_mut().enumerate() {
                for to in 0..count {
                    if mask & (1 << (from * count + to)) != 0 {
                        targets.push(to);
                    }
                }
            }
            for entry in 0..count {
                compare(&outgoing, entry);
            }
        }
    }
    compare(&[], 0);
    compare(&[vec![1, 2], vec![3], vec![3], vec![1, 2, 4], vec![]], 0);
    compare(&[vec![1, 1, 2], vec![3, 3], vec![3], vec![]], 0);
    for count in [63, 64, 65, 127, 128, 130] {
        let mut outgoing = vec![Vec::new(); count];
        for (from, targets) in outgoing.iter_mut().enumerate() {
            targets.push((from + 1) % count);
            if from % 3 == 0 {
                targets.push((from + 2) % count);
                targets.push((from + 2) % count);
            }
        }
        compare(&outgoing, count / 2);
        outgoing[0].clear();
        compare(&outgoing, count / 2);
    }
    assert_eq!(schedule(&[vec![], vec![]], &[vec![1], vec![]], 0), None);
    assert_eq!(schedule(&[vec![]], &[vec![1]], 0), None);
    assert_eq!(
        schedule(&[vec![]], &[vec![1]], 0),
        original_schedule(&[vec![]], &[vec![1]], 0)
    );
    for (incoming, outgoing, entry) in [
        (vec![vec![], vec![0]], vec![vec![1], vec![], vec![]], 0),
        (vec![vec![]], vec![vec![], vec![]], 0),
    ] {
        assert_eq!(
            schedule(&incoming, &outgoing, entry),
            original_schedule(&incoming, &outgoing, entry),
        );
    }
}
