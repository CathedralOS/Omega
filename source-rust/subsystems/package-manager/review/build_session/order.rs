// Computes a deterministic post-order (dependency-first) schedule of packages in a resolved closure for a review session.

use crate::declarations::PackageKey;
use crate::resolution::graph::{ResolvedPackageClosure, ResolvedPackageSourceClosure};

pub(crate) fn dependency_first_package_order(
    closure: &ResolvedPackageSourceClosure,
) -> Vec<PackageKey> {
    fn visit<'graph>(
        graph: &'graph ResolvedPackageClosure,
        position: usize,
        visited: &mut [bool],
        scratch: &mut Vec<(&'graph PackageKey, usize)>,
        ordered: &mut Vec<PackageKey>,
    ) {
        if visited[position] {
            return;
        }
        visited[position] = true;
        let node = &graph.packages()[position];
        let dependencies = node.dependencies();
        match dependencies {
            [] => {}
            [only] => {
                let target_position = graph
                    .package_position(only.target())
                    .expect("validated closure contains every traversed package");
                if !visited[target_position] {
                    visit(graph, target_position, visited, scratch, ordered);
                }
            }
            _ => {
                // Reuse one contiguous `scratch` stack across DFS frames so each node
                // only sorts its unvisited outgoing edges when they are not already ordered.
                let frame_start = scratch.len();
                for dependency in dependencies {
                    let target = dependency.target();
                    let target_position = graph
                        .package_position(target)
                        .expect("validated closure contains every traversed package");
                    if !visited[target_position] {
                        scratch.push((target, target_position));
                    }
                }
                let frame_end = scratch.len();
                if frame_end - frame_start > 1 {
                    let already_sorted = scratch[frame_start..frame_end]
                        .windows(2)
                        .all(|pair| pair[0].0 <= pair[1].0);
                    if !already_sorted {
                        scratch[frame_start..frame_end].sort_unstable_by_key(|(left, _)| *left);
                    }
                }
                for offset in frame_start..frame_end {
                    let target_position = scratch[offset].1;
                    if !visited[target_position] {
                        visit(graph, target_position, visited, scratch, ordered);
                    }
                }
                scratch.truncate(frame_start);
            }
        }
        ordered.push(node.source().key().clone());
    }

    let graph = closure.graph();
    let root_position = graph
        .package_position(graph.root())
        .expect("validated closure contains its root package");
    let mut visited = vec![false; graph.packages().len()];
    let mut scratch = Vec::new();
    let mut ordered = Vec::with_capacity(closure.custodies().len());
    visit(
        graph,
        root_position,
        &mut visited,
        &mut scratch,
        &mut ordered,
    );
    ordered
}
