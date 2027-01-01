// Stable adjacency for the Stage 06 counterexample graph. Forward search
// groups by source, while lower-bound propagation groups by target.
use super::Edge;

pub(super) struct EdgeRows {
    // Absolute offsets for nodes 0..count and a terminal offset, followed
    // by edge indices. The graph retains ownership of all weights.
    packed: std::sync::Arc<[usize]>,
}

impl EdgeRows {
    pub(super) fn by_source(node_count: usize, edges: &[Edge]) -> Self {
        Self::build(node_count, edges, |edge| edge.from)
    }

    pub(super) fn by_target(node_count: usize, edges: &[Edge]) -> Self {
        Self::build(node_count, edges, |edge| edge.to)
    }

    fn build(node_count: usize, edges: &[Edge], endpoint: impl Fn(&Edge) -> usize) -> Self {
        let first_edge = node_count + 1;
        let mut packed = vec![0usize; first_edge + edges.len()];
        let offsets = &mut packed[..node_count];
        for edge in edges {
            offsets[endpoint(edge)] += 1;
        }

        let mut end = first_edge;
        for offset in offsets {
            end += *offset;
            *offset = end;
        }
        packed[node_count] = end;

        // Fill each row backwards. Its end becomes its start, preserving
        // insertion order without a second cursor array.
        for (index, edge) in edges.iter().enumerate().rev() {
            let node = endpoint(edge);
            packed[node] -= 1;
            let slot = packed[node];
            packed[slot] = index;
        }
        Self {
            packed: std::sync::Arc::from(packed),
        }
    }

    pub(super) fn row(&self, node: usize) -> &[usize] {
        &self.packed[self.packed[node]..self.packed[node + 1]]
    }
}

#[cfg(test)]
mod tests {
    use super::{Edge, EdgeRows};
    use bignum::BigInt;

    #[test]
    fn both_directions_keep_empty_rows_and_insertion_order() {
        let edges = [(2, 1), (1, 2), (2, 2), (1, 1)].map(|(from, to)| Edge {
            from,
            to,
            weight: BigInt::zero(),
        });
        let outgoing = EdgeRows::by_source(4, &edges);
        let incoming = EdgeRows::by_target(4, &edges);
        for rows in [&outgoing, &incoming] {
            assert_eq!(rows.packed.len(), 5 + edges.len());
            assert!(rows.row(0).is_empty());
            assert!(rows.row(3).is_empty());
        }
        assert_eq!(outgoing.row(1), [1, 3]);
        assert_eq!(outgoing.row(2), [0, 2]);
        assert_eq!(incoming.row(1), [0, 3]);
        assert_eq!(incoming.row(2), [1, 2]);
        assert!(EdgeRows::by_source(1, &[]).row(0).is_empty());
    }
}
