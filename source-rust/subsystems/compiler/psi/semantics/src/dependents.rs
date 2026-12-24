// Marks every row that depends, directly or through others, on a marked row.

use arena::{CsrBuilder, CsrError};

/// Extends `marked` with every row that reaches a marked row through
/// `edges`, where `(dependency, dependent)` says that `dependent` reads
/// `dependency`. Refuses an edge that names a row outside `marked`, because
/// skipping it would leave a stale row unmarked.
pub fn mark_dependents(edges: &[(u32, u32)], marked: &mut [bool]) -> Result<(), CsrError> {
    let rows = u32::try_from(marked.len()).map_err(|_| CsrError::TooManyItems)?;
    let mut counts = CsrBuilder::new(rows);
    for &(dependency, dependent) in edges {
        if dependent >= rows {
            return Err(CsrError::RowOutOfRange {
                row: dependent,
                rows,
            });
        }
        counts.count(dependency)?;
    }
    if edges.is_empty() {
        return Ok(());
    }
    let mut fill = counts.start_fill()?;
    for &(dependency, dependent) in edges {
        fill.push(dependency, dependent)?;
    }
    let dependents = fill.finish()?;
    let mut worklist: Vec<u32> = (0..rows).filter(|&row| marked[row as usize]).collect();
    while let Some(dependency) = worklist.pop() {
        for &dependent in dependents.row(dependency) {
            if !std::mem::replace(&mut marked[dependent as usize], true) {
                worklist.push(dependent);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn marks_spread_across_chains_and_cycles_and_leave_islands() {
        // 0 reads 1, 1 reads 2, 2 and 3 read each other, 4 reads 5, 7 is alone.
        let edges = [(1, 0), (2, 1), (3, 2), (2, 3), (5, 4)];
        let mut marked = [false, false, false, true, false, false, false, true];
        mark_dependents(&edges, &mut marked).unwrap();
        assert_eq!(marked, [true, true, true, true, false, false, false, true]);
    }

    #[test]
    fn an_edge_outside_the_table_is_refused() {
        for edge in [(2, 0), (0, 2)] {
            assert_eq!(
                mark_dependents(&[edge], &mut [true, false]),
                Err(CsrError::RowOutOfRange { row: 2, rows: 2 })
            );
        }
        assert_eq!(mark_dependents(&[], &mut []), Ok(()));
    }
}
