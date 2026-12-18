// We validate that a canonical source-closure subject forms one closed,
// reachable, acyclic graph using an iterative O(V + E) DFS over pre-resolved
// CSR package edge ranges and target indices where each package enters the
// stack at most once.

use super::super::{CanonicalSourceClosureSubjectError as Error, usage::Budget};

#[derive(Clone, Copy)]
struct WalkFrame {
    package: u32,   // Dense package index into `edge_ranges`.
    next_edge: u32, // Next unread edge index in `edge_targets`.
    end_edge: u32,  // Exclusive end of this package's slice in `edge_targets`.
}

pub(super) fn validate(
    package_count: usize,
    edge_ranges: &[(u32, u32)],
    edge_targets: &[u32],
    root: usize,
    budget: &mut Budget,
) -> Result<(), Error> {
    if edge_targets.is_empty() {
        return if package_count == 1 {
            Ok(())
        } else {
            Err(invalid())
        };
    }
    if u32::try_from(package_count).is_err()
        || u32::try_from(edge_targets.len()).is_err()
        || edge_ranges.len() != package_count
    {
        return Err(invalid());
    }
    // DFS mark per package: 0 = unvisited, 1 = on active stack (cycle if re-entered), 2 = finished.
    let mut states = budget.reserve::<u8>(package_count)?;
    states.resize(package_count, 0);
    let mut stack = budget.reserve::<WalkFrame>(package_count)?;
    let (root_start, root_end) = edge_ranges[root];
    let mut visited = 1usize;
    if root_start == root_end {
        states[root] = 2;
    } else {
        states[root] = 1;
        stack.push(WalkFrame {
            package: root as u32,
            next_edge: root_start,
            end_edge: root_end,
        });
    }
    while let Some(frame) = stack.last_mut() {
        if frame.next_edge < frame.end_edge {
            let target = edge_targets[frame.next_edge as usize] as usize;
            frame.next_edge += 1;
            match states[target] {
                1 => return Err(invalid()),
                2 => {}
                _ => {
                    let (target_start, target_end) = edge_ranges[target];
                    visited += 1;
                    if target_start == target_end {
                        states[target] = 2;
                    } else {
                        states[target] = 1;
                        stack.push(WalkFrame {
                            package: target as u32,
                            next_edge: target_start,
                            end_edge: target_end,
                        });
                    }
                }
            }
        } else {
            states[frame.package as usize] = 2;
            stack.pop();
        }
    }
    if visited != package_count {
        return Err(invalid());
    }
    Ok(())
}

fn invalid() -> Error {
    Error::new("source-closure subject does not form one closed reachable acyclic graph")
}
