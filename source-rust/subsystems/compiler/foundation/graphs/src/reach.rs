//! Resolve finite set unions after callers have named exact dependency rows.
//! Selection and authority stay with the caller; an unresolved row or cycle
//! never supplies an empty service set.

pub struct ReachRow<Item> {
    pub fixed: Vec<Item>,
    pub dependencies: Vec<Option<usize>>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ReachResolutionError {
    InvalidDependency { row: usize, dependency: usize },
    Unresolved(Vec<(usize, usize)>),
}

fn canonicalize<Item: Ord>(items: &mut Vec<Item>) {
    let mut needs_sort = false;
    let mut needs_dedup = false;
    for pair in items.windows(2) {
        match pair[0].cmp(&pair[1]) {
            std::cmp::Ordering::Less => {}
            std::cmp::Ordering::Equal => needs_dedup = true,
            std::cmp::Ordering::Greater => {
                needs_sort = true;
                needs_dedup = true;
                break;
            }
        }
    }
    if needs_sort {
        items.sort_unstable();
    }
    if needs_dedup {
        items.dedup();
    }
}

/// Keep each result in its input position. A row is canonicalized once, after
/// its children complete, and its contribution is copied only to its parents.
pub fn resolve<Item: Ord + Clone>(
    mut rows: Vec<ReachRow<Item>>,
) -> Result<Vec<Vec<Item>>, ReachResolutionError> {
    if rows.iter().all(|row| row.dependencies.is_empty()) {
        return Ok(rows
            .into_iter()
            .map(|mut row| {
                canonicalize(&mut row.fixed);
                row.fixed
            })
            .collect());
    }

    let count = rows.len();
    let mut parent_offsets = vec![0usize; count + 1];
    // Slot zero stays zero. Each following slot holds a degree, then a
    // write cursor that advances from the row's start to its exclusive end.
    let parent_cursors = &mut parent_offsets[1..];
    let mut remaining = Vec::with_capacity(count);
    let mut ready = Vec::with_capacity(count);

    for (position, row) in rows.iter_mut().enumerate() {
        let mut deps_need_sort = false;
        let mut deps_need_dedup = false;
        for pair in row.dependencies.windows(2) {
            match pair[0].cmp(&pair[1]) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => {
                    if pair[0].is_some() {
                        deps_need_dedup = true;
                    }
                }
                std::cmp::Ordering::Greater => {
                    deps_need_sort = true;
                    deps_need_dedup = true;
                    break;
                }
            }
        }
        if deps_need_sort {
            row.dependencies.sort_unstable();
        }
        if deps_need_dedup {
            row.dependencies
                .dedup_by(|left, right| left.is_some() && left == right);
        }
        for dependency in row.dependencies.iter().flatten().copied() {
            let Some(degree) = parent_cursors.get_mut(dependency) else {
                return Err(ReachResolutionError::InvalidDependency {
                    row: position,
                    dependency,
                });
            };
            *degree += 1;
        }
        remaining.push(row.dependencies.len());
        if row.dependencies.is_empty() {
            ready.push(position);
        }
    }

    let mut total_edges = 0usize;
    for cursor in parent_cursors.iter_mut() {
        let degree = *cursor;
        *cursor = total_edges;
        total_edges += degree;
    }
    let mut parent_edges = vec![0usize; total_edges];
    for (position, row) in rows.iter().enumerate() {
        for dependency in row.dependencies.iter().flatten().copied() {
            let cursor = &mut parent_cursors[dependency];
            parent_edges[*cursor] = position;
            *cursor += 1;
        }
    }

    let mut head = 0usize;
    while head < ready.len() {
        let position = ready[head];
        head += 1;
        // A pass-through row inherits its child's canonical order.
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
            canonicalize(&mut resolved);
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
    fn independent_rows_keep_input_order_and_canonicalize_each_set() {
        assert_eq!(resolve::<u32>(vec![]), Ok(vec![]));
        let result = resolve(vec![row(&[9, 3, 9], &[]), row(&[], &[]), row(&[0], &[])]);
        assert_eq!(result, Ok(vec![vec![3, 9], vec![], vec![0]]));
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
    fn resolved_edges_leave_each_missing_dependency_outstanding() {
        let result = resolve(vec![
            row(&[11], &[]),
            row(&[], &[Some(3), None, Some(0), None, Some(0)]),
            row(&[], &[Some(0)]),
            row(&[22], &[]),
        ]);
        assert_eq!(result, Err(ReachResolutionError::Unresolved(vec![(1, 2)])));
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
