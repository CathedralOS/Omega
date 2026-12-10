// Dependency-first scheduling of the packages a review session builds.

use crate::declarations::PackageKey;
use crate::resolution::graph::{ResolvedPackageClosure, ResolvedPackageSourceClosure};

pub(crate) fn dependency_first_package_order(
    closure: &ResolvedPackageSourceClosure,
) -> Vec<PackageKey> {
    fn visit(
        graph: &ResolvedPackageClosure,
        position: usize,
        visited: &mut [bool],
        ordered: &mut Vec<PackageKey>,
    ) {
        if visited[position] {
            return;
        }
        visited[position] = true;
        let node = &graph.packages()[position];
        let mut dependencies: Vec<(&PackageKey, usize)> = node
            .dependencies()
            .iter()
            .map(|dependency| {
                let target = dependency.target();
                let target_position = graph
                    .package_position(target)
                    .expect("validated closure contains every traversed package");
                (target, target_position)
            })
            .collect();
        dependencies.sort_unstable_by_key(|(left, _)| *left);
        for (_, target_position) in dependencies {
            if !visited[target_position] {
                visit(graph, target_position, visited, ordered);
            }
        }
        ordered.push(node.source().key().clone());
    }

    let graph = closure.graph();
    let root_position = graph
        .package_position(graph.root())
        .expect("validated closure contains its root package");
    let mut visited = vec![false; graph.packages().len()];
    let mut ordered = Vec::with_capacity(closure.custodies().len());
    visit(graph, root_position, &mut visited, &mut ordered);
    ordered
}
