// Flat 1D CSR directed graph and iterative 2-state Tarjan SCC decomposition for call-graph and control-flow cycle analysis.

use crate::storage::places::InlineBitset;
use arena::{CsrBuilder, CsrTable};

/// Flat 1D Compressed Sparse Row (CSR) directed graph backed by `arena::CsrTable<u32>`
/// over dense node indices `0..node_count`. Avoids per-node `Vec` allocations and
/// keeps adjacency lists contiguous in L1/L2 cache.
#[derive(Debug, Clone)]
pub(crate) struct CsrGraph {
    table: CsrTable<u32>,
}

impl Default for CsrGraph {
    fn default() -> Self {
        Self {
            table: CsrBuilder::new(0)
                .start_fill::<u32>()
                .expect("empty csr")
                .finish()
                .expect("empty csr"),
        }
    }
}

impl CsrGraph {
    /// Builds a flat CSR graph from `(source, target)` edges in two linear passes
    /// (`CsrBuilder` count -> prefix sum -> scatter). Reject unrepresentable graphs and out-of-range endpoints.
    pub(crate) fn from_edges(node_count: usize, edges: &[(usize, usize)]) -> Option<Self> {
        let rows = u32::try_from(node_count).ok()?;
        u32::try_from(edges.len()).ok()?;
        let mut builder = CsrBuilder::new(rows);
        for &(source, target) in edges {
            if source >= node_count || target >= node_count {
                return None;
            }
            builder.count(source as u32).ok()?;
        }
        let mut fill = builder.start_fill::<u32>().ok()?;
        for &(source, target) in edges {
            fill.push(source as u32, target as u32).ok()?;
        }
        let table = fill.finish().ok()?;
        Some(Self { table })
    }

    /// Builds a deduplicated flat CSR graph where each node's neighbor slice is
    /// sorted ascending with duplicates removed.
    #[cfg(test)]
    pub(crate) fn from_edges_dedup(node_count: usize, edges: &[(usize, usize)]) -> Self {
        let mut deduped = edges.to_vec();
        deduped.sort_unstable();
        deduped.dedup();
        Self::from_edges(node_count, &deduped).unwrap()
    }

    #[inline]
    pub(crate) fn node_count(&self) -> usize {
        self.table.row_count()
    }

    #[inline]
    pub(crate) fn row(&self, node: usize) -> std::ops::Range<usize> {
        let row_slice = self.table.row(node as u32);
        let base = self.table.items().as_ptr() as usize;
        let start = (row_slice.as_ptr() as usize - base) / std::mem::size_of::<u32>();
        start..start + row_slice.len()
    }

    #[inline]
    pub(crate) fn neighbors(&self, node: usize) -> &[u32] {
        self.table.row(node as u32)
    }

    #[inline]
    pub(crate) fn has_self_loop(&self, node: usize) -> bool {
        let needle = node as u32;
        self.neighbors(node).contains(&needle)
    }

    /// Computes all strongly connected components in $O(V + E)$ time using an
    /// iterative 2-state Tarjan DFS (zero call-stack recursion, zero hard caps).
    /// Components are emitted in reverse topological order (callees before callers).
    pub(crate) fn tarjan_scc(&self, mut visit_cycle: impl FnMut(&[u32])) -> TarjanScc {
        let count = self.node_count();
        if count == 0 {
            return TarjanScc::default();
        }
        if self.table.items().is_empty() {
            // Fast path: edgeless graph has `count` trivial acyclic singleton SCCs.
            return TarjanScc {
                #[cfg(test)]
                component_of: (0..count as u32).collect(),
                #[cfg(test)]
                component_offsets: (0..=count as u32).collect(),
                #[cfg(test)]
                component_nodes: (0..count as u32).collect(),
                cyclic_nodes: InlineBitset::new(),
            };
        }

        const UNVISITED: u32 = u32::MAX;
        let mut disc = vec![UNVISITED; count];
        let mut low = vec![0u32; count];
        let mut on_stack = vec![0u8; count];
        let mut tarjan_stack: Vec<u32> = Vec::with_capacity(count.min(64));

        // Explicit 2-state iterative DFS frames: (node, next_edge_offset).
        let mut dfs_node: Vec<u32> = Vec::with_capacity(count.min(64));
        let mut dfs_edge: Vec<usize> = Vec::with_capacity(count.min(64));

        #[cfg(test)]
        let mut component_of = vec![0u32; count];
        #[cfg(test)]
        let mut component_offsets = Vec::with_capacity(count + 1);
        #[cfg(test)]
        component_offsets.push(0u32);
        let mut component_nodes = Vec::with_capacity(count);
        let mut cyclic_nodes = InlineBitset::new();
        let mut next_disc = 0u32;

        for root in 0..count {
            if disc[root] != UNVISITED {
                continue;
            }
            disc[root] = next_disc;
            low[root] = next_disc;
            next_disc += 1;
            on_stack[root] = 1;
            tarjan_stack.push(root as u32);
            dfs_node.push(root as u32);
            dfs_edge.push(0);

            while let Some(&current_u32) = dfs_node.last() {
                let current = current_u32 as usize;
                let edge_cursor = *dfs_edge.last().expect("parallel dfs stack");
                let neighbors = self.neighbors(current);

                if edge_cursor < neighbors.len() {
                    *dfs_edge.last_mut().expect("parallel dfs stack") = edge_cursor + 1;
                    let neighbor = neighbors[edge_cursor] as usize;
                    if disc[neighbor] == UNVISITED {
                        disc[neighbor] = next_disc;
                        low[neighbor] = next_disc;
                        next_disc += 1;
                        on_stack[neighbor] = 1;
                        tarjan_stack.push(neighbor as u32);
                        dfs_node.push(neighbor as u32);
                        dfs_edge.push(0);
                    } else if on_stack[neighbor] != 0 {
                        let neighbor_disc = disc[neighbor];
                        if neighbor_disc < low[current] {
                            low[current] = neighbor_disc;
                        }
                    }
                } else {
                    dfs_node.pop();
                    dfs_edge.pop();
                    if low[current] == disc[current] {
                        #[cfg(test)]
                        let component_id = (component_offsets.len() - 1) as u32;
                        let start_len = component_nodes.len();
                        loop {
                            let member_u32 = tarjan_stack.pop().expect("tarjan stack non-empty");
                            let member = member_u32 as usize;
                            on_stack[member] = 0;
                            #[cfg(test)]
                            {
                                component_of[member] = component_id;
                            }
                            component_nodes.push(member_u32);
                            if member == current {
                                break;
                            }
                        }
                        let member_count = component_nodes.len() - start_len;
                        if member_count > 1 || self.has_self_loop(current) {
                            visit_cycle(&component_nodes[start_len..]);
                            for &member_u32 in &component_nodes[start_len..] {
                                cyclic_nodes.insert(member_u32 as usize);
                            }
                        }
                        #[cfg(test)]
                        component_offsets.push(component_nodes.len() as u32);
                    }
                    if let Some(&parent_u32) = dfs_node.last() {
                        let parent = parent_u32 as usize;
                        if low[current] < low[parent] {
                            low[parent] = low[current];
                        }
                    }
                }
            }
        }

        TarjanScc {
            #[cfg(test)]
            component_of,
            #[cfg(test)]
            component_offsets,
            #[cfg(test)]
            component_nodes,
            cyclic_nodes,
        }
    }

    /// Kahn's algorithm on just the retained transfers. Parallel edges
    /// contribute separately to both the initial and the removed indegrees.
    pub(crate) fn is_acyclic(&self) -> bool {
        if self.table.items().is_empty() {
            return true;
        }
        let mut incoming = vec![0u32; self.node_count()];
        for &target in self.table.items() {
            incoming[target as usize] += 1;
        }
        let mut ready = Vec::new();
        for (node, &degree) in incoming.iter().enumerate() {
            if degree == 0 {
                ready.push(node);
            }
        }
        let mut remaining = self.node_count();
        while let Some(node) = ready.pop() {
            remaining -= 1;
            for &target in self.neighbors(node) {
                let degree = &mut incoming[target as usize];
                *degree -= 1;
                if *degree == 0 {
                    ready.push(target as usize);
                }
            }
        }
        remaining == 0
    }
}

/// Result of iterative 2-state Tarjan SCC decomposition over a [`CsrGraph`].
#[derive(Debug, Clone, Default)]
pub(crate) struct TarjanScc {
    #[cfg(test)]
    component_of: Vec<u32>, // Maps dense node index -> reverse-topological SCC id (callees before callers).
    #[cfg(test)]
    component_offsets: Vec<u32>, // CSR offsets into component_nodes (length component_count + 1).
    #[cfg(test)]
    component_nodes: Vec<u32>, // Flat member list grouped by component id.
    cyclic_nodes: InlineBitset, // Set for every node in a multi-node SCC or with a self-loop.
}

impl TarjanScc {
    #[inline]
    #[cfg(test)]
    pub(crate) fn component_count(&self) -> usize {
        self.component_offsets.len().saturating_sub(1)
    }

    #[inline]
    #[cfg(test)]
    pub(crate) fn component_of(&self, node: usize) -> u32 {
        self.component_of[node]
    }

    #[inline]
    #[cfg(test)]
    pub(crate) fn component_members(&self, component: usize) -> &[u32] {
        let start = self.component_offsets[component] as usize;
        let end = self.component_offsets[component + 1] as usize;
        &self.component_nodes[start..end]
    }

    #[inline]
    #[cfg(test)]
    pub(crate) fn is_node_cyclic(&self, node: usize) -> bool {
        self.cyclic_nodes.contains(node)
    }

    #[inline]
    #[cfg(test)]
    pub(crate) fn is_acyclic(&self) -> bool {
        self.cyclic_nodes.is_empty()
    }

    /// Consumes the SCC result and returns the `InlineBitset` of all cyclic nodes.
    #[inline]
    pub(crate) fn into_cyclic_nodes(self) -> InlineBitset {
        self.cyclic_nodes
    }
}

/// Computes the `InlineBitset` of blocks participating in any cycle directly
/// over a CSR adjacency slice `(succ_offsets, succ_targets)` using an O(1)
/// backedge fast-out followed by iterative 2-state Tarjan SCC ($O(V + E)$).
pub(crate) fn cyclic_blocks_csr(
    succ_offsets: &[usize],
    succ_targets: &[semantic_vocabulary::BlockId],
    reverse_postorder: &[semantic_vocabulary::BlockId],
) -> InlineBitset {
    let count = succ_offsets.len().saturating_sub(1);
    if count == 0 || succ_targets.is_empty() {
        return InlineBitset::new();
    }
    // A DFS forest reverse postorder is a strict topological order iff no edge
    // points to an equal-or-earlier RPO rank; acyclic machines skip Tarjan.
    let mut rpo_rank = vec![0usize; count];
    for (rank, &block) in reverse_postorder.iter().enumerate() {
        rpo_rank[(block.get() - 1) as usize] = rank;
    }
    let has_backedge = (0..count).any(|source_slot| {
        let source_rank = rpo_rank[source_slot];
        succ_targets[succ_offsets[source_slot]..succ_offsets[source_slot + 1]]
            .iter()
            .any(|target| rpo_rank[(target.get() - 1) as usize] <= source_rank)
    });
    if !has_backedge {
        return InlineBitset::new();
    }
    let mut builder = CsrBuilder::new(count as u32);
    for slot in 0..count {
        for &target in &succ_targets[succ_offsets[slot]..succ_offsets[slot + 1]] {
            builder.count(slot as u32).ok();
            let _ = target;
        }
    }
    let mut fill = builder.start_fill::<u32>().expect("csr fill");
    for slot in 0..count {
        for &target in &succ_targets[succ_offsets[slot]..succ_offsets[slot + 1]] {
            fill.push(slot as u32, (target.get() - 1) as u32).ok();
        }
    }
    let csr = CsrGraph {
        table: fill.finish().expect("csr finish"),
    };
    csr.tarjan_scc(|_| {}).into_cyclic_nodes()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kahn_and_tarjan_agree_with_reachability_on_every_four_node_graph() {
        for mask in 0..=u16::MAX {
            let mut paths = [0u16; 4];
            let mut edges = Vec::new();
            for (source, row) in paths.iter_mut().enumerate() {
                *row = (mask >> (4 * source)) & 15;
                for target in 0..4 {
                    if *row & (1 << target) != 0 {
                        edges.push((source, target));
                    }
                }
            }
            for via in 0..4 {
                for source in 0..4 {
                    if paths[source] & (1 << via) != 0 {
                        paths[source] |= paths[via];
                    }
                }
            }
            let graph = CsrGraph::from_edges(4, &edges).unwrap();
            let mut visited = [false; 4];
            graph.tarjan_scc(|members| {
                for &member in members {
                    let node = member as usize;
                    assert!(!std::mem::replace(&mut visited[node], true));
                    for other in 0..4 {
                        let mutual =
                            paths[node] & (1 << other) != 0 && paths[other] & (1 << node) != 0;
                        assert_eq!(members.contains(&(other as u32)), mutual);
                    }
                }
            });
            for (node, row) in paths.iter().enumerate() {
                assert_eq!(visited[node], row & (1 << node) != 0);
            }
            assert_eq!(graph.is_acyclic(), !visited.contains(&true));
        }
    }

    #[test]
    fn kahn_counts_parallel_edges_and_rejects_invalid_endpoints() {
        assert!(CsrGraph::from_edges(0, &[]).unwrap().is_acyclic());
        assert!(CsrGraph::from_edges(2, &[(0, 2)]).is_none());
        assert!(CsrGraph::from_edges(2, &[(2, 0)]).is_none());
        let graph = CsrGraph::from_edges(3, &[(1, 2), (0, 1), (1, 2), (0, 1)]).unwrap();
        assert!(graph.is_acyclic());
        assert_eq!(graph.neighbors(1), &[2, 2]);
    }

    #[test]
    fn tarjan_scc_identifies_acyclic_self_loop_and_mutual_components_in_reverse_topo_order() {
        // 0 -> 1 -> 2 -> 1 (mutual cycle {1, 2}), 2 -> 3 (acyclic), 3 -> 4 -> 4 (self-loop {4})
        let edges = [(0, 1), (1, 2), (2, 1), (2, 3), (3, 4), (4, 4), (0, 1)];
        let graph = CsrGraph::from_edges_dedup(5, &edges);
        assert_eq!(graph.neighbors(0), &[1]);
        let scc = graph.tarjan_scc(|_| {});
        assert!(!scc.is_acyclic());
        assert_eq!(scc.component_count(), 4);

        // Node 4 is a self-loop SCC; nodes 1 & 2 share a mutual SCC; 0 & 3 are acyclic.
        assert!(!scc.is_node_cyclic(0));
        assert!(scc.is_node_cyclic(1));
        assert!(scc.is_node_cyclic(2));
        assert!(!scc.is_node_cyclic(3));
        assert!(scc.is_node_cyclic(4));
        assert_eq!(scc.component_of(1), scc.component_of(2));
        assert_ne!(scc.component_of(0), scc.component_of(1));
        assert_ne!(scc.component_of(3), scc.component_of(4));

        // Reverse topological order: callees have smaller component IDs than callers.
        assert!(scc.component_of(4) < scc.component_of(3));
        assert!(scc.component_of(3) < scc.component_of(1));
        assert!(scc.component_of(1) < scc.component_of(0));
    }

    #[test]
    fn tarjan_scc_handles_large_spill_and_deep_chain_without_recursion() {
        // 2,500-node chain plus a 3-node mutual cycle at nodes 2000..=2002 (exceeds 64-bit inline).
        const N: usize = 2_500;
        let mut edges = Vec::with_capacity(N + 1);
        for node in 0..N - 1 {
            edges.push((node, node + 1));
        }
        edges.push((2002, 2000));
        let graph = CsrGraph::from_edges(N, &edges).unwrap();
        let scc = graph.tarjan_scc(|_| {});
        assert!(!scc.is_acyclic());
        assert!(scc.is_node_cyclic(2000));
        assert!(scc.is_node_cyclic(2001));
        assert!(scc.is_node_cyclic(2002));
        assert!(!scc.is_node_cyclic(0));
        assert!(!scc.is_node_cyclic(1999));
        assert!(!scc.is_node_cyclic(2003));
        assert!(!scc.is_node_cyclic(N - 1));
        assert_eq!(scc.component_of(2000), scc.component_of(2001));
        assert_eq!(scc.component_of(2001), scc.component_of(2002));
        assert_eq!(
            scc.component_members(scc.component_of(2000) as usize).len(),
            3
        );
    }

    #[test]
    fn csr_call_graph_and_tarjan_scc_release_microbench() {
        use std::hint::black_box;
        use std::time::Instant;

        // 128-node call graph with 3 mutual-recursion SCCs and forward DAG edges.
        const VERTEX_COUNT: usize = 128;
        let mut edges = Vec::new();
        for source_vertex in 0..VERTEX_COUNT {
            if source_vertex + 1 < VERTEX_COUNT {
                edges.push((source_vertex, source_vertex + 1));
            }
            if source_vertex + 7 < VERTEX_COUNT {
                edges.push((source_vertex, source_vertex + 7));
            }
        }
        edges.extend([(10, 8), (50, 47), (110, 106)]);
        let graph = CsrGraph::from_edges_dedup(VERTEX_COUNT, &edges);

        // Baseline: O(V^3) Warshall transitive closure for cycle detection.
        const WARSHALL_ITERS: usize = 200;
        let start_warshall = Instant::now();
        let mut warshall_cyclic = 0usize;
        for _ in 0..WARSHALL_ITERS {
            let mut reach = vec![false; VERTEX_COUNT * VERTEX_COUNT];
            for &(source_vertex, destination_vertex) in &edges {
                reach[source_vertex * VERTEX_COUNT + destination_vertex] = true;
            }
            for intermediate_vertex in 0..VERTEX_COUNT {
                for origin in 0..VERTEX_COUNT {
                    if reach[origin * VERTEX_COUNT + intermediate_vertex] {
                        for destination in 0..VERTEX_COUNT {
                            if reach[intermediate_vertex * VERTEX_COUNT + destination] {
                                reach[origin * VERTEX_COUNT + destination] = true;
                            }
                        }
                    }
                }
            }
            for source_vertex in 0..VERTEX_COUNT {
                if reach[source_vertex * VERTEX_COUNT + source_vertex] {
                    warshall_cyclic += 1;
                }
            }
            black_box(&reach);
        }
        let warshall_us = start_warshall.elapsed().as_micros() as f64 / WARSHALL_ITERS as f64;

        // New: O(V + E) flat CSR iterative 2-state Tarjan SCC.
        const TARJAN_ITERS: usize = 5_000;
        let start_tarjan = Instant::now();
        let mut tarjan_cyclic = 0usize;
        for _ in 0..TARJAN_ITERS {
            let scc = graph.tarjan_scc(|_| {});
            for source_vertex in 0..VERTEX_COUNT {
                if scc.is_node_cyclic(source_vertex) {
                    tarjan_cyclic += 1;
                }
            }
            black_box(&scc);
        }
        let tarjan_us = start_tarjan.elapsed().as_micros() as f64 / TARJAN_ITERS as f64;

        assert_eq!(
            warshall_cyclic / WARSHALL_ITERS,
            tarjan_cyclic / TARJAN_ITERS
        );
        eprintln!(
            "BENCH_STAGE06_SCC (V={VERTEX_COUNT}, E={}): warshall_o_v3={warshall_us:.2}us tarjan_csr={tarjan_us:.2}us speedup={:.1}x",
            edges.len(),
            warshall_us / tarjan_us.max(0.001),
        );
    }
}
