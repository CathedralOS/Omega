// Builds a compact BFS predecessor tree over a `ResolvedPackageSourceClosure` for deterministic shortest root-to-package explanation paths.

use super::ResolvedPackageSourceClosure;
use crate::declarations::dependencies::read::DependencyPurpose;
use crate::declarations::{AliasName, PackageKey};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DependencyRequestPathStep {
    pub(super) requester: PackageKey,
    pub(super) purpose: DependencyPurpose,
    pub(super) dependency_index: usize,
    pub(super) alias: AliasName,
    pub(super) target: PackageKey,
}

impl DependencyRequestPathStep {
    pub fn alias(&self) -> &AliasName {
        &self.alias
    }

    pub fn target(&self) -> &PackageKey {
        &self.target
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DependencyRequestPath {
    pub(super) root: PackageKey,
    pub(super) steps: Vec<DependencyRequestPathStep>,
}

impl DependencyRequestPath {
    pub fn root(&self) -> &PackageKey {
        &self.root
    }

    pub fn steps(&self) -> &[DependencyRequestPathStep] {
        &self.steps
    }
}

const NO_PREDECESSOR: (u32, u32) = (u32::MAX, u32::MAX);

#[inline]
fn compact_index(index: usize) -> Option<u32> {
    u32::try_from(index).ok().filter(|&slot| slot != u32::MAX)
}

pub(crate) struct DependencyRequestPaths<'closure> {
    closure: &'closure ResolvedPackageSourceClosure,
    root_position: u32,
    predecessors: Vec<(u32, u32)>, // Indexed by package slot: `(requester_position, edge_slot)`, or `NO_PREDECESSOR`.
}

impl<'closure> DependencyRequestPaths<'closure> {
    // Runs one BFS in authored edge order so shortest-path ties break deterministically
    // independent of query order. When `stop_position` is set, single-target lookups stop
    // as soon as that node is reached.
    pub(super) fn new_with_stop_position(
        closure: &'closure ResolvedPackageSourceClosure,
        stop_position: Option<usize>,
    ) -> Option<Self> {
        let graph = closure.graph();
        let root_position = compact_index(graph.package_position(graph.root())?)?;
        let stop_position = match stop_position {
            Some(position) => Some(compact_index(position)?),
            None => None,
        };
        let mut predecessors = vec![NO_PREDECESSOR; graph.packages().len()];
        if stop_position == Some(root_position) {
            return Some(Self {
                closure,
                root_position,
                predecessors,
            });
        }
        let mut pending: Vec<u32> = Vec::with_capacity(graph.packages().len());
        pending.push(root_position);
        let mut next = 0;
        'traverse: while next < pending.len() {
            let requester_position = pending[next];
            next += 1;
            let requester = &graph.packages()[requester_position as usize];
            for (edge_position, dependency) in requester.dependencies().iter().enumerate() {
                let target_position = compact_index(graph.package_position(dependency.target())?)?;
                if target_position == root_position
                    || predecessors[target_position as usize] != NO_PREDECESSOR
                {
                    continue;
                }
                let edge_slot = compact_index(edge_position)?;
                predecessors[target_position as usize] = (requester_position, edge_slot);
                if stop_position == Some(target_position) {
                    break 'traverse;
                }
                pending.push(target_position);
            }
        }
        Some(Self {
            closure,
            root_position,
            predecessors,
        })
    }

    pub(super) fn path_at(&self, target_position: usize) -> Option<DependencyRequestPath> {
        let graph = self.closure.graph();
        if target_position >= graph.packages().len() {
            return None;
        }
        let mut current = compact_index(target_position)?;
        let mut steps = Vec::new();
        while current != self.root_position {
            let (requester_position, edge_position) = self.predecessors[current as usize];
            if requester_position == u32::MAX {
                return None;
            }
            let requester = &graph.packages()[requester_position as usize];
            let dependency = &requester.dependencies()[edge_position as usize];
            steps.push(DependencyRequestPathStep {
                requester: requester.source().key().clone(),
                purpose: dependency.purpose(),
                dependency_index: dependency.dependency_index(),
                alias: dependency.alias().clone(),
                target: dependency.target().clone(),
            });
            current = requester_position;
        }
        steps.reverse();
        Some(DependencyRequestPath {
            root: graph.root().clone(),
            steps,
        })
    }
}
