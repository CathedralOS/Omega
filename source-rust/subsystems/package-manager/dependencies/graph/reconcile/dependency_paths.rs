// We build one borrowed predecessor tree over an immutable source closure for a
// batch of package explanation paths. Entries name graph-owned edges; package
// keys and aliases are copied only into requested output paths, and authored
// edge order decides shortest-path ties independent of query order.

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

pub(crate) struct DependencyRequestPaths<'closure> {
    closure: &'closure ResolvedPackageSourceClosure,
    root_position: usize,
    predecessors: Vec<Option<(usize, usize)>>,
}

impl<'closure> DependencyRequestPaths<'closure> {
    pub(super) fn new(
        closure: &'closure ResolvedPackageSourceClosure,
        stop_at: Option<&PackageKey>,
    ) -> Option<Self> {
        let graph = closure.graph();
        let root_position = graph.package_position(graph.root())?;
        let stop_position = stop_at.and_then(|key| graph.package_position(key));
        let mut predecessors = vec![None; graph.packages().len()];
        if stop_position == Some(root_position) {
            return Some(Self {
                closure,
                root_position,
                predecessors,
            });
        }
        let mut pending = Vec::with_capacity(graph.packages().len());
        pending.push(root_position);
        let mut next = 0;
        'traverse: while next < pending.len() {
            let requester_position = pending[next];
            next += 1;
            let requester = &graph.packages()[requester_position];
            for (edge_position, dependency) in requester.dependencies().iter().enumerate() {
                let target_position = graph.package_position(dependency.target())?;
                if target_position == root_position || predecessors[target_position].is_some() {
                    continue;
                }
                predecessors[target_position] = Some((requester_position, edge_position));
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

    pub(crate) fn path(&self, target: &PackageKey) -> Option<DependencyRequestPath> {
        self.closure.custody(target)?;
        let graph = self.closure.graph();
        let mut current = graph.package_position(target)?;
        let mut steps = Vec::new();
        while current != self.root_position {
            let (requester_position, edge_position) = self.predecessors[current]?;
            let requester = &graph.packages()[requester_position];
            let dependency = &requester.dependencies()[edge_position];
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
