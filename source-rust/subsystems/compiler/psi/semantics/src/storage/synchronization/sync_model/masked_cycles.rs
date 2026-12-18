// Support module for `sync_model`: verifies that the reachable
// interrupt-masked CFG subgraph is a DAG after deleting `must_unmask` edges
// and uncontested consumed-wake edges, catching masked inner sub-cycles that
// existential SCC checks miss.

use super::predicates::ValuePredicate;
use crate::storage::synchronization::lock_order::{ConflictCheck, LockResource};
use std::num::NonZeroUsize;
use std::ops::Range;

/// The source block owns a range in the feasible successor table. Store
/// one-based handles so block and predicate zero are distinct from absence.
#[derive(Default)]
pub(in crate::storage::synchronization) struct MaskedCfgEdge {
    target: Option<NonZeroUsize>, // 1-based target block slot; None for an absent/pruned edge.
    must_unmask: bool,            // True when taking this edge is guaranteed to unmask interrupts.
    /// A conflicting non-zero write can re-arm a consumed wake cell.
    consumed_wake: Option<NonZeroUsize>, // 1-based index into `wait_predicates` if this edge consumes a wake claim.
}

impl MaskedCfgEdge {
    pub fn new(target: Option<usize>) -> Self {
        Self {
            target: target.and_then(|index| NonZeroUsize::new(index + 1)),
            ..Self::default()
        }
    }

    pub fn target(&self) -> Option<usize> {
        self.target.map(|handle| handle.get() - 1)
    }

    /// Replace both facts on every visit, including when the claim disappears.
    pub fn classify(&mut self, must_unmask: bool, consumed_wake: Option<usize>) {
        self.must_unmask = must_unmask;
        self.consumed_wake = consumed_wake.and_then(|index| NonZeroUsize::new(index + 1));
    }
}

/// Walk each reachable row once. An active block retains its own continuation
/// so a deep chain needs neither a recursive call nor a growing stack.
pub(in crate::storage::synchronization) fn masked_subgraph_is_acyclic(
    reachable: &[bool],
    successor_ranges: &[Range<usize>],
    successors: &[MaskedCfgEdge],
    wait_predicates: &[(LockResource, ValuePredicate)],
    non_zero_writes: &[LockResource],
) -> bool {
    #[derive(Clone, Copy)]
    enum Visit {
        Unseen,
        Active { parent: usize, next_edge: usize },
        Complete,
    }

    let mut inline = [Visit::Unseen; 64];
    let mut large;
    let visits = if reachable.len() <= inline.len() {
        &mut inline[..reachable.len()]
    } else {
        large = vec![Visit::Unseen; reachable.len()];
        &mut large[..]
    };
    for root in 0..reachable.len() {
        if !reachable[root] || !matches!(visits[root], Visit::Unseen) {
            continue;
        }
        // Finishing the root resumes at its own completed slot.
        let mut source = root;
        visits[root] = Visit::Active {
            parent: root,
            next_edge: successor_ranges[root].start,
        };
        while let Visit::Active { parent, next_edge } = &mut visits[source] {
            if *next_edge == successor_ranges[source].end {
                let finished = source;
                source = *parent;
                visits[finished] = Visit::Complete;
                continue;
            }
            let edge = &successors[*next_edge];
            *next_edge += 1;
            let Some(target) = edge.target() else {
                continue;
            };
            if edge.must_unmask || reachable.get(target) != Some(&true) {
                continue;
            }
            if let Some(predicate) = edge.consumed_wake {
                let (subject, _) = &wait_predicates[predicate.get() - 1];
                if !non_zero_writes
                    .iter()
                    .any(|written| written.conflicts_with(subject))
                {
                    continue;
                }
            }
            match visits[target] {
                Visit::Complete => continue,
                Visit::Active { .. } => return false,
                Visit::Unseen => {
                    visits[target] = Visit::Active {
                        parent: source,
                        next_edge: successor_ranges[target].start,
                    };
                    source = target;
                }
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    fn masked(target: usize) -> MaskedCfgEdge {
        MaskedCfgEdge::new(Some(target))
    }

    fn unmask(target: usize) -> MaskedCfgEdge {
        let mut edge = masked(target);
        edge.classify(true, None);
        edge
    }

    #[test]
    fn default_edge_and_revisited_claim_keep_slot_zero_distinct() {
        assert_eq!(MaskedCfgEdge::default().target(), None);
        let mut edge = masked(0);
        assert_eq!(edge.target(), Some(0));
        edge.classify(false, Some(0));
        assert_eq!(edge.consumed_wake, NonZeroUsize::new(1));
        edge.classify(false, None);
        assert_eq!(edge.consumed_wake, None);
        assert_eq!(edge.target(), Some(0));
        assert!(size_of::<MaskedCfgEdge>() <= 3 * size_of::<usize>());
    }

    fn acyclic(reachable: &[bool], ranges: &[Range<usize>], edges: &[MaskedCfgEdge]) -> bool {
        masked_subgraph_is_acyclic(reachable, ranges, edges, &[], &[])
    }

    #[test]
    fn valid_interrupt_wait_loop_with_consumed_claim_self_edge_is_acyclic() {
        // The claim clears the cell. Only the idle path unmasks interrupts.
        let mut claim = masked(1);
        claim.classify(false, Some(0));
        let edges = [masked(1), masked(2), claim, unmask(1)];
        let predicates = [(LockResource::formal(0, vec![]), ValuePredicate::Ne(0))];
        let check = |writes: &[LockResource]| {
            masked_subgraph_is_acyclic(&[true; 3], &[0..1, 1..3, 3..4], &edges, &predicates, writes)
        };
        assert!(check(&[]));
        assert!(check(&[LockResource::formal(1, vec![])]));
        assert!(!check(&[LockResource::formal(0, vec![])]));
    }

    #[test]
    fn r11_02_masked_inner_sub_cycle_is_rejected() {
        // The sleep path through 3 unmasks interrupts. The spin through 4 does not.
        let edges = [
            masked(1),
            masked(2),
            masked(3),
            masked(4),
            unmask(1),
            masked(1),
        ];
        assert!(!acyclic(
            &[true; 5],
            &[0..1, 1..2, 2..4, 4..5, 5..6],
            &edges
        ));
    }

    #[test]
    fn unconsumed_masked_self_edge_is_rejected() {
        assert!(!acyclic(&[true; 2], &[0..1, 1..2], &[masked(1), masked(1)]));
    }

    #[test]
    fn multi_hop_masked_cycle_inside_unmasked_scc_is_rejected() {
        let edges = [
            masked(1),
            masked(2),
            masked(4),
            masked(3),
            masked(1),
            unmask(1),
        ];
        assert!(!acyclic(
            &[true; 5],
            &[0..1, 1..3, 3..4, 4..5, 5..6],
            &edges
        ));
    }

    #[test]
    fn unreachable_masked_cycle_does_not_reject_acyclic_reachable_graph() {
        let edges = [masked(1), unmask(0), masked(3), masked(2)];
        assert!(acyclic(
            &[true, true, false, false],
            &[0..1, 1..2, 2..3, 3..4],
            &edges
        ));
    }

    #[test]
    fn three_block_graphs_agree_with_explicit_cycle_enumeration() {
        for edge_mask in 0..512 {
            let edges: Vec<_> = (0..9)
                .map(|slot| {
                    if edge_mask & (1 << slot) == 0 {
                        unmask(slot % 3)
                    } else {
                        masked(slot % 3)
                    }
                })
                .collect();
            for reachable_mask in 0..8 {
                let reachable = [0, 1, 2].map(|block| reachable_mask & (1 << block) != 0);
                let linked = |source: usize, target: usize| {
                    reachable[source]
                        && reachable[target]
                        && !edges[source * 3 + target].must_unmask
                };
                let cycle = (0..3).any(|source| {
                    let next = (source + 1) % 3;
                    linked(source, source) || (linked(source, next) && linked(next, source))
                }) || (linked(0, 1) && linked(1, 2) && linked(2, 0))
                    || (linked(0, 2) && linked(2, 1) && linked(1, 0));
                assert_eq!(
                    acyclic(&reachable, &[0..3, 3..6, 6..9], &edges),
                    !cycle,
                    "edge mask {edge_mask}, reachable mask {reachable_mask}"
                );
            }
        }
    }

    #[test]
    fn masked_parallel_edge_survives_at_inline_boundary_and_on_deep_chains() {
        for count in [64, 65, 16384] {
            let reachable = vec![true; count];
            let mut ranges: Vec<_> = (0..count).map(|source| source..source + 1).collect();
            let mut edges: Vec<_> = (1..count).map(masked).collect();
            edges.extend([unmask(0), masked(count), MaskedCfgEdge::default()]);
            ranges[count - 1].end = edges.len();
            assert!(acyclic(&reachable, &ranges, &edges));
            edges.push(masked(0));
            ranges[count - 1].end = edges.len();
            assert!(!acyclic(&reachable, &ranges, &edges));
        }
    }
}
