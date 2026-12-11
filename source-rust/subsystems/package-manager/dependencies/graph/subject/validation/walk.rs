// We validate that a canonical source-closure subject forms one closed,
// reachable, acyclic graph using an iterative exact-key DFS where each package
// enters the stack at most once.

use super::super::{
    CanonicalDependencySourceSelection, CanonicalSourceClosureSubjectError as Error, usage::Budget,
};
use super::selected_edge_range;
use crate::resolution::graph::ResolvedSourceIdentity;

#[derive(Clone, Copy)]
struct WalkFrame {
    package: u32,
    next_edge: u32,
    end_edge: u32,
}

pub(super) fn validate(
    packages: &[ResolvedSourceIdentity],
    edges: &[CanonicalDependencySourceSelection],
    root: usize,
    budget: &mut Budget,
) -> Result<(), Error> {
    if u32::try_from(packages.len()).is_err() || u32::try_from(edges.len()).is_err() {
        return Err(invalid());
    }
    let mut states = budget.reserve::<u8>(packages.len())?;
    states.resize(packages.len(), 0);
    let mut stack = budget.reserve::<WalkFrame>(packages.len())?;
    let root_edges = selected_edge_range(edges, &packages[root]);
    let mut visited = 1usize;
    if root_edges.is_empty() {
        states[root] = 2;
    } else {
        states[root] = 1;
        stack.push(WalkFrame {
            package: root as u32,
            next_edge: root_edges.start as u32,
            end_edge: root_edges.end as u32,
        });
    }
    while let Some(frame) = stack.last_mut() {
        if frame.next_edge < frame.end_edge {
            let edge = &edges[frame.next_edge as usize];
            frame.next_edge += 1;
            let target = ResolvedSourceIdentity::index_in(packages, edge.selected.key())
                .ok_or_else(invalid)?;
            match states[target] {
                1 => return Err(invalid()),
                2 => {}
                _ => {
                    let target_edges = selected_edge_range(edges, &packages[target]);
                    visited += 1;
                    if target_edges.is_empty() {
                        states[target] = 2;
                    } else {
                        states[target] = 1;
                        stack.push(WalkFrame {
                            package: target as u32,
                            next_edge: target_edges.start as u32,
                            end_edge: target_edges.end as u32,
                        });
                    }
                }
            }
        } else {
            states[frame.package as usize] = 2;
            stack.pop();
        }
    }
    if visited != packages.len() {
        return Err(invalid());
    }
    Ok(())
}

fn invalid() -> Error {
    Error::new("source-closure subject does not form one closed reachable acyclic graph")
}
