//! Universal (`∀`) masked-subgraph acyclicity check for interrupt wait loops.
//!
//! Instead of checking whether *some* block in an SCC unmasks interrupts (an
//! existential shortcut that misses masked inner sub-cycles such as `R11_02`),
//! delete all `must_unmask` edges and all proved strictly-consumed wake-claim
//! self-edges, then require the remaining reachable masked subgraph to be a DAG.

/// A single reachable CFG edge classified for masked-cycle checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct MaskedCfgEdge {
    pub from: usize,
    pub to: usize,
    /// `true` iff every execution along this edge definitely unmasks interrupts
    /// (`sti` or a `definitely_enables_interrupts` callee without a trailing
    /// `cli`).
    pub must_unmask: bool,
    /// `true` iff this edge is guarded by a strictly consumed wake claim (e.g.
    /// `fetch_and(0)` clearing the wake cell so the edge cannot fire twice
    /// without an unmasking interrupt handler re-arming the cell) and the
    /// machine never writes a non-zero value to that cell.
    pub consumed_wake_edge: bool,
}

/// Returns `true` iff deleting all `must_unmask` edges and proved
/// `consumed_wake_edge` edges leaves the reachable CFG acyclic.
pub(in crate::storage::synchronization) fn masked_subgraph_is_acyclic(
    block_count: usize,
    reachable: &[bool],
    edges: &[MaskedCfgEdge],
) -> bool {
    if block_count == 0 || edges.is_empty() {
        return true;
    }
    let mut offsets = vec![0usize; block_count + 1];
    let mut edge_total = 0usize;
    for edge in edges {
        if edge.from >= block_count || edge.to >= block_count {
            continue;
        }
        if !reachable[edge.from] || !reachable[edge.to] {
            continue;
        }
        if edge.must_unmask || edge.consumed_wake_edge {
            continue;
        }
        offsets[edge.from + 1] += 1;
        edge_total += 1;
    }
    if edge_total == 0 {
        return true;
    }
    for i in 0..block_count {
        offsets[i + 1] += offsets[i];
    }
    let mut cursor = offsets[..block_count].to_vec();
    let mut targets = vec![0usize; edge_total];
    for edge in edges {
        if edge.from >= block_count || edge.to >= block_count {
            continue;
        }
        if !reachable[edge.from] || !reachable[edge.to] {
            continue;
        }
        if edge.must_unmask || edge.consumed_wake_edge {
            continue;
        }
        targets[cursor[edge.from]] = edge.to;
        cursor[edge.from] += 1;
    }

    // Standard 3-color iterative DFS: 0 = unvisited, 1 = on stack, 2 = done.
    let mut color = vec![0u8; block_count];
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for start in 0..block_count {
        if !reachable[start] || color[start] != 0 {
            continue;
        }
        color[start] = 1;
        stack.push((start, offsets[start]));
        while let Some((node, next_idx)) = stack.last_mut() {
            let u = *node;
            if *next_idx < offsets[u + 1] {
                let v = targets[*next_idx];
                *next_idx += 1;
                match color[v] {
                    0 => {
                        color[v] = 1;
                        stack.push((v, offsets[v]));
                    }
                    1 => return false,
                    _ => {}
                }
            } else {
                color[u] = 2;
                stack.pop();
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_interrupt_wait_loop_with_consumed_claim_self_edge_is_acyclic() {
        // 0: entry -> 1: wait
        // 1: wait -> 2: sleep (Idle)
        // 1: wait -> 1: wait (Claimed, consumed wake self-edge)
        // 2: sleep -> 1: wait (must_unmask: sti; hlt)
        let reachable = [true, true, true];
        let edges = [
            MaskedCfgEdge {
                from: 0,
                to: 1,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 1,
                to: 2,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 1,
                to: 1,
                must_unmask: false,
                consumed_wake_edge: true,
            },
            MaskedCfgEdge {
                from: 2,
                to: 1,
                must_unmask: true,
                consumed_wake_edge: false,
            },
        ];
        assert!(masked_subgraph_is_acyclic(3, &reachable, &edges));
    }

    #[test]
    fn r11_02_masked_inner_sub_cycle_is_rejected() {
        // 0: entry -> 1: wait
        // 1: wait -> 2: choose
        // 2: choose -> 3: sleep (must_unmask) -> 1: wait
        // 2: choose -> 4: masked_spin (no sti) -> 1: wait
        let reachable = [true, true, true, true, true];
        let edges = [
            MaskedCfgEdge {
                from: 0,
                to: 1,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 1,
                to: 2,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 2,
                to: 3,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 3,
                to: 1,
                must_unmask: true,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 2,
                to: 4,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 4,
                to: 1,
                must_unmask: false,
                consumed_wake_edge: false,
            },
        ];
        assert!(!masked_subgraph_is_acyclic(5, &reachable, &edges));
    }

    #[test]
    fn unconsumed_masked_self_edge_is_rejected() {
        let reachable = [true, true];
        let edges = [
            MaskedCfgEdge {
                from: 0,
                to: 1,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 1,
                to: 1,
                must_unmask: false,
                consumed_wake_edge: false,
            },
        ];
        assert!(!masked_subgraph_is_acyclic(2, &reachable, &edges));
    }

    #[test]
    fn multi_hop_masked_cycle_inside_unmasked_scc_is_rejected() {
        // 0 -> 1 -> 2 -> 3 -> 1 (3-hop masked cycle) alongside unmasked 1 -> 4 -> 1.
        let reachable = [true, true, true, true, true];
        let edges = [
            MaskedCfgEdge {
                from: 0,
                to: 1,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 1,
                to: 2,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 2,
                to: 3,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 3,
                to: 1,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 1,
                to: 4,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 4,
                to: 1,
                must_unmask: true,
                consumed_wake_edge: false,
            },
        ];
        assert!(!masked_subgraph_is_acyclic(5, &reachable, &edges));
    }

    #[test]
    fn unreachable_masked_cycle_does_not_reject_acyclic_reachable_graph() {
        // Nodes 2 <-> 3 form a masked cycle, but are unreachable from entry 0.
        let reachable = [true, true, false, false];
        let edges = [
            MaskedCfgEdge {
                from: 0,
                to: 1,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 1,
                to: 0,
                must_unmask: true,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 2,
                to: 3,
                must_unmask: false,
                consumed_wake_edge: false,
            },
            MaskedCfgEdge {
                from: 3,
                to: 2,
                must_unmask: false,
                consumed_wake_edge: false,
            },
        ];
        assert!(masked_subgraph_is_acyclic(4, &reachable, &edges));
    }
}
