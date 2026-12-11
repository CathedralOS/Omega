//! Resolve finite set unions after callers have named exact dependency rows.
//! Selection and authority stay with the caller; an unresolved row or cycle
//! never supplies an empty service set.

pub struct ReachRow<T> {
    pub fixed: Vec<T>,
    pub dependencies: Vec<Option<usize>>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ReachResolutionError {
    InvalidDependency { row: usize, dependency: usize },
    Unresolved(Vec<(usize, usize)>),
}

/// Keep each result in its input position. A row is canonicalized once, after
/// its children complete, and its contribution is copied only to its parents.
pub fn resolve<T: Ord + Clone>(
    mut rows: Vec<ReachRow<T>>,
) -> Result<Vec<Vec<T>>, ReachResolutionError> {
    let count = rows.len();
    let mut parent_counts = vec![0usize; count];
    let mut remaining = Vec::with_capacity(count);
    let mut ready = Vec::with_capacity(count);
    let mut total_edges = 0usize;

    for (position, row) in rows.iter_mut().enumerate() {
        row.dependencies.sort_unstable();
        row.dependencies
            .dedup_by(|left, right| left.is_some() && left == right);
        for dependency in row.dependencies.iter().flatten().copied() {
            let Some(degree) = parent_counts.get_mut(dependency) else {
                return Err(ReachResolutionError::InvalidDependency {
                    row: position,
                    dependency,
                });
            };
            *degree += 1;
            total_edges += 1;
        }
        remaining.push(row.dependencies.len());
        if row.dependencies.is_empty() {
            ready.push(position);
        }
    }

    // Build a flat CSR parent adjacency table (2 allocations total instead of `count` Vecs).
    let mut parent_offsets = Vec::with_capacity(count + 1);
    let mut offset = 0usize;
    parent_offsets.push(0);
    for degree in &mut parent_counts {
        let start = offset;
        offset += *degree;
        *degree = start;
        parent_offsets.push(offset);
    }
    let mut parent_edges = vec![0usize; total_edges];
    for (position, row) in rows.iter().enumerate() {
        for dependency in row.dependencies.iter().flatten().copied() {
            let slot = parent_counts[dependency];
            parent_edges[slot] = position;
            parent_counts[dependency] = slot + 1;
        }
    }

    let mut head = 0usize;
    while head < ready.len() {
        let position = ready[head];
        head += 1;
        // Gather from already-canonicalized children once `position` is ready rather than
        // repeatedly extending every parent `Vec` during child notification.
        if rows[position].fixed.is_empty() && rows[position].dependencies.len() == 1 {
            if let Some(dependency) = rows[position].dependencies[0] {
                let inherited = rows[dependency].fixed.clone();
                rows[position].fixed = inherited;
            }
        } else {
            let mut resolved = std::mem::take(&mut rows[position].fixed);
            if !rows[position].dependencies.is_empty() {
                let additional: usize = rows[position]
                    .dependencies
                    .iter()
                    .flatten()
                    .map(|&dependency| rows[dependency].fixed.len())
                    .sum();
                resolved.reserve(additional);
                for dependency in rows[position].dependencies.iter().flatten().copied() {
                    resolved.extend_from_slice(&rows[dependency].fixed);
                }
            }
            if resolved.len() > 1 {
                resolved.sort_unstable();
                resolved.dedup();
            }
            rows[position].fixed = resolved;
        }
        let edge_start = parent_offsets[position];
        let edge_end = parent_offsets[position + 1];
        for &parent in &parent_edges[edge_start..edge_end] {
            remaining[parent] -= 1;
            if remaining[parent] == 0 {
                ready.push(parent);
            }
        }
    }
    if head != count {
        return Err(ReachResolutionError::Unresolved(
            remaining
                .iter()
                .enumerate()
                .filter_map(|(position, &remaining)| {
                    (remaining != 0).then_some((position, remaining))
                })
                .collect(),
        ));
    }
    Ok(rows.into_iter().map(|row| row.fixed).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(fixed: &[u32], dependencies: &[Option<usize>]) -> ReachRow<u32> {
        ReachRow {
            fixed: fixed.to_vec(),
            dependencies: dependencies.to_vec(),
        }
    }

    #[test]
    fn staggered_children_keep_the_earlier_contribution() {
        let result = resolve(vec![
            row(&[], &[Some(1), Some(2)]),
            row(&[11], &[]),
            row(&[], &[Some(3)]),
            row(&[22], &[]),
        ])
        .unwrap();
        assert_eq!(result, [vec![11, 22], vec![11], vec![22], vec![22]]);
    }

    #[test]
    fn shared_children_and_duplicate_edges_do_not_drop_or_repeat_services() {
        let result = resolve(vec![
            row(&[3], &[Some(1), Some(2), Some(1)]),
            row(&[1], &[Some(3)]),
            row(&[2], &[Some(3)]),
            row(&[1, 1], &[]),
        ])
        .unwrap();
        assert_eq!(result[0], [1, 2, 3]);
    }

    #[test]
    fn pass_through_chain_preserves_canonical_child_order() {
        let result = resolve(vec![
            row(&[], &[Some(1)]),
            row(&[], &[Some(2)]),
            row(&[9, 3, 9, 1], &[]),
        ])
        .unwrap();
        assert_eq!(result, [vec![1, 3, 9], vec![1, 3, 9], vec![1, 3, 9]]);
    }

    #[test]
    fn cycles_and_missing_children_remain_unresolved() {
        for rows in [
            vec![row(&[], &[Some(1)]), row(&[], &[Some(0)])],
            vec![row(&[], &[None]), row(&[1], &[])],
        ] {
            assert!(matches!(
                resolve(rows),
                Err(ReachResolutionError::Unresolved(_))
            ));
        }
        assert_eq!(
            resolve(vec![row(&[], &[Some(1)])]),
            Err(ReachResolutionError::InvalidDependency {
                row: 0,
                dependency: 1
            })
        );
    }
}
