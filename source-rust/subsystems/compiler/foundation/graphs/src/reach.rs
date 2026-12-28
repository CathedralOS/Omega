// Topological finite-set union solver over caller-indexed dependency rows, surfacing missing edges and cycles as `ReachResolutionError::Unresolved`.

pub struct ReachRow<Item> {
    pub fixed: Vec<Item>, // Items directly contributed by this row (canonicalized during resolution).
    pub dependencies: Vec<Option<usize>>, // Child row indices; `None` marks a missing dependency that keeps this row unresolved.
}

#[derive(Debug, PartialEq, Eq)]
pub enum ReachResolutionError {
    InvalidDependency { row: usize, dependency: usize }, // Out-of-bounds child index referenced by `row`.
    Unresolved(Vec<(usize, usize)>), // `(row_index, remaining_dependency_count)` for every row blocked by a cycle or `None` edge.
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
    assert!(u32::try_from(count).is_ok(), "reach row count exceeds u32");
    let mut parent_offsets = vec![0u32; count + 1];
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
            // Keep distinct `None` entries intact so each missing dependency stays counted in `remaining`.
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
            *degree = degree
                .checked_add(1)
                .expect("reach parent edge degree exceeds u32");
        }
        let dep_count =
            u32::try_from(row.dependencies.len()).expect("reach row dependency count exceeds u32");
        remaining.push(dep_count);
        if dep_count == 0 {
            ready.push(position as u32);
        }
    }

    let mut total_edges = 0u32;
    for cursor in parent_cursors.iter_mut() {
        let degree = *cursor;
        *cursor = total_edges;
        total_edges = total_edges
            .checked_add(degree)
            .expect("reach parent edge count exceeds u32");
    }
    let mut parent_edges = vec![0u32; total_edges as usize];
    for (position, row) in rows.iter().enumerate() {
        let position_u32 = position as u32;
        for dependency in row.dependencies.iter().flatten().copied() {
            let cursor = &mut parent_cursors[dependency];
            parent_edges[*cursor as usize] = position_u32;
            *cursor += 1;
        }
    }

    let mut head = 0usize;
    while head < ready.len() {
        let position = ready[head] as usize;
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
        let edge_start = parent_offsets[position] as usize;
        let edge_end = parent_offsets[position + 1] as usize;
        for &parent in &parent_edges[edge_start..edge_end] {
            let parent_index = parent as usize;
            remaining[parent_index] -= 1;
            if remaining[parent_index] == 0 {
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
                    (remaining != 0).then_some((position, remaining as usize))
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

    #[test]
    fn eighty_row_chain_with_pass_through_and_diamond_resolves_canonically() {
        let mut rows = Vec::with_capacity(80);
        // Row 0 joins row 1 and row 78 with duplicate dependency on row 1.
        rows.push(row(&[900], &[Some(1), Some(78), Some(1)]));
        // Rows 1..78 form a pass-through chain down to row 78, with row 40 adding item 400.
        for idx in 1..78 {
            if idx == 40 {
                rows.push(row(&[400], &[Some(idx + 1)]));
            } else {
                rows.push(row(&[], &[Some(idx + 1)]));
            }
        }
        // Row 78 depends on leaf row 79 and adds item 780.
        rows.push(row(&[780], &[Some(79)]));
        // Leaf row 79 has unsorted duplicate items.
        rows.push(row(&[30, 10, 30, 20], &[]));

        let result = resolve(rows).expect("80-row DAG resolves");
        assert_eq!(result[79], [10, 20, 30]);
        assert_eq!(result[78], [10, 20, 30, 780]);
        assert_eq!(result[41], [10, 20, 30, 780]);
        assert_eq!(result[40], [10, 20, 30, 400, 780]);
        assert_eq!(result[1], [10, 20, 30, 400, 780]);
        assert_eq!(result[0], [10, 20, 30, 400, 780, 900]);
    }
}
