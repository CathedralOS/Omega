//! Physical stack guards need the frame and arrival bridge of each handler.
//! These edges are a subset of the closed callback roster. Ordinary callback
//! references alone impose no ordering on physical planning.
// Support module for `callback_thunks`: builds a flat CSR graph of surviving
// installed-handler dependencies and topologically orders them iteratively so
// deep handler chains never overflow the host call stack.

/// Flat compressed-sparse-row `u32` dependency graph for installed handlers.
pub struct HandlerDependencyCsr {
    offsets: Vec<u32>, // Length `node_count + 1`; node `u`'s outgoing edges live in `targets[offsets[u]..offsets[u + 1]]`.
    targets: Vec<u32>, // Flat destination placement indices.
}

impl HandlerDependencyCsr {
    pub fn from_directed_edges(node_count: usize, edges: &[(u32, u32)]) -> Self {
        let mut offsets = vec![0u32; node_count + 1];
        for &(source, _) in edges {
            offsets[source as usize + 1] += 1;
        }
        let mut running = 0u32;
        for slot in 0..node_count {
            let degree = offsets[slot + 1];
            offsets[slot + 1] = running;
            running += degree;
        }
        let mut targets = vec![0u32; running as usize];
        for &(source, target) in edges {
            let target_position = offsets[source as usize + 1] as usize;
            targets[target_position] = target;
            offsets[source as usize + 1] += 1;
        }
        Self { offsets, targets }
    }

    pub(super) fn dependencies(&self, placement: usize) -> &[u32] {
        &self.targets[self.offsets[placement] as usize..self.offsets[placement + 1] as usize]
    }

    #[inline]
    pub fn node_count(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }
}

/// Visit only surviving installation edges. The first list contains exactly the
/// dependencies of the root's numeric guards, in dependency order. The second
/// finishes the private roster after the root's own frame has been planned.
pub fn handler_planning_order(
    dependencies: &HandlerDependencyCsr,
    root_handlers: &[usize],
    retained: &[usize],
) -> Result<(Vec<usize>, Vec<usize>), &'static str> {
    if root_handlers.is_empty() && retained.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum State {
        Unseen,
        Visiting,
        Finished,
    }
    let node_count = dependencies.node_count();
    let offsets = &dependencies.offsets;
    let targets = &dependencies.targets;
    let mut states = vec![State::Unseen; node_count];
    let mut pending: Vec<(u32, u32)> = Vec::new();
    let mut visit = |roots: &[usize]| -> Result<Vec<usize>, &'static str> {
        let mut order = Vec::new();
        for &root in roots {
            let Some(&root_state) = states.get(root) else {
                return Err("installed handler is outside the callback roster");
            };
            if root_state == State::Finished {
                continue;
            }
            let r_start = offsets[root];
            let r_end = offsets[root + 1];
            if r_start >= r_end {
                // Leaf root fast path: finish without touching the DFS stack.
                states[root] = State::Finished;
                order.push(root);
                continue;
            }
            states[root] = State::Visiting;
            pending.push((root as u32, r_start));
            while let Some((node_u32, edge_pos)) = pending.last_mut() {
                let node = *node_u32 as usize;
                let edge_end = offsets[node + 1];
                if *edge_pos < edge_end {
                    let child = targets[*edge_pos as usize] as usize;
                    *edge_pos += 1;
                    match states.get(child) {
                        None => return Err("installed handler is outside the callback roster"),
                        Some(State::Visiting) => {
                            return Err(
                                "installer and handler have a cyclic executable resource dependency",
                            );
                        }
                        Some(State::Finished) => {}
                        Some(State::Unseen) => {
                            let c_start = offsets[child];
                            let c_end = offsets[child + 1];
                            if c_start >= c_end {
                                // Leaf child fast path: finish without touching the DFS stack.
                                states[child] = State::Finished;
                                order.push(child);
                            } else {
                                states[child] = State::Visiting;
                                pending.push((child as u32, c_start));
                            }
                        }
                    }
                } else {
                    states[node] = State::Finished;
                    order.push(node);
                    pending.pop();
                }
            }
        }
        Ok(order)
    };
    let before_root = visit(root_handlers)?;
    Ok((before_root, visit(retained)?))
}

#[cfg(test)]
mod tests {
    use super::{HandlerDependencyCsr, handler_planning_order};

    #[test]
    fn shared_handlers_precede_each_installer_and_ordinary_callbacks_follow_root() {
        let edges = HandlerDependencyCsr::from_directed_edges(5, &[(0, 2), (1, 2), (3, 1), (4, 4)]);
        assert_eq!(
            handler_planning_order(&edges, &[0], &[0, 3, 1, 2]),
            Ok((vec![2, 0], vec![1, 3]))
        );
        assert_eq!(
            handler_planning_order(&edges, &[], &[4]).unwrap_err(),
            "installer and handler have a cyclic executable resource dependency"
        );
        assert!(handler_planning_order(&edges, &[5], &[]).is_err());

        let oob_target = HandlerDependencyCsr::from_directed_edges(2, &[(0, 9)]);
        assert_eq!(
            handler_planning_order(&oob_target, &[0], &[]).unwrap_err(),
            "installed handler is outside the callback roster"
        );
    }

    #[test]
    fn nested_installations_use_bounded_heap_work() {
        let count = 50_000usize;
        let raw_edges: Vec<(u32, u32)> = (0..count - 1)
            .map(|node| (node as u32, (node + 1) as u32))
            .collect();
        let edges = HandlerDependencyCsr::from_directed_edges(count, &raw_edges);
        let (order, rest) = handler_planning_order(&edges, &[0], &[]).unwrap();
        assert!(order.into_iter().eq((0..count).rev()));
        assert!(rest.is_empty());
    }
}
