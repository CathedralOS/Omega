//! Disjoint function ranges for native compilation.
//! The driver supplies scheduling only. Stage owners partition their inputs,
//! check the returned ordinals and interpret failures in source order.

pub trait FunctionRanges {
    fn workers() -> usize;

    /// Fork independent stage work on this scheduler. The sequential
    /// scheduler and deterministic test schedulers evaluate in input order.
    fn join<Left: Send, Right: Send>(
        left: impl FnOnce() -> Left + Send,
        right: impl FnOnce() -> Right + Send,
    ) -> (Left, Right) {
        (left(), right())
    }

    fn map<T: Send, R: Send>(jobs: Vec<T>, run: impl Fn(T) -> R + Sync + Send) -> Vec<R>;
}

pub struct SingleRange;
impl FunctionRanges for SingleRange {
    fn workers() -> usize {
        1
    }
    fn map<T: Send, R: Send>(jobs: Vec<T>, run: impl Fn(T) -> R + Sync + Send) -> Vec<R> {
        jobs.into_iter().map(run).collect()
    }
}

fn width<Workers: FunctionRanges>(count: usize) -> usize {
    count.div_ceil(Workers::workers()).max(1)
}

pub fn map_ranges<Workers: FunctionRanges, R: Send>(
    count: usize,
    run: impl Fn(std::ops::Range<usize>) -> R + Sync + Send,
) -> Vec<R> {
    let width = width::<Workers>(count);
    if count <= width {
        return vec![run(0..count)];
    }
    let jobs = (0..count)
        .step_by(width)
        .map(|start| start..(start + width).min(count));
    ordered::<Workers, _, _>(jobs, run)
}

pub fn map_chunks_mut<Workers: FunctionRanges, T: Send, R: Send>(
    rows: &mut [T],
    run: impl Fn(&mut [T]) -> R + Sync + Send,
) -> Vec<R> {
    let width = width::<Workers>(rows.len());
    if rows.len() <= width {
        return vec![run(rows)];
    }
    ordered::<Workers, _, _>(rows.chunks_mut(width), run)
}

/// Run disjoint jobs in parallel and require every result in input order.
pub fn ordered<Workers: FunctionRanges, T: Send, R: Send>(
    jobs: impl Iterator<Item = T>,
    run: impl Fn(T) -> R + Sync + Send,
) -> Vec<R> {
    let jobs: Vec<_> = jobs.enumerate().collect();
    let count = jobs.len();
    let results = Workers::map(jobs, |(ordinal, job)| (ordinal, run(job)));
    assert_eq!(results.len(), count, "native worker omitted a range");
    results
        .into_iter()
        .enumerate()
        .map(|(index, (ordinal, result))| {
            assert_eq!(index, ordinal, "native worker changed range order");
            result
        })
        .collect()
}

/// Split adjacent functions by estimated work, without splitting a large
/// function or creating an empty job. Each pass supplies its own row counts.
/// The returned counts also size worker-local output slabs.
pub fn instruction_ranges(
    counts: impl ExactSizeIterator<Item = usize>,
    workers: usize,
) -> Vec<(std::ops::Range<usize>, usize)> {
    let count = counts.len();
    let counts: Vec<_> = counts.collect();
    let mut remaining = counts.iter().sum::<usize>();
    let mut parts = Vec::with_capacity(workers.min(count));
    let mut start = 0;
    for lanes in (1..=workers.max(1).min(count)).rev() {
        let goal = remaining.div_ceil(lanes);
        let mut end = start + 1;
        let mut size = counts[start];
        while end <= count - lanes && (lanes == 1 || size < goal) {
            if lanes > 1 && (size + counts[end]).abs_diff(goal) > goal - size {
                break;
            }
            size += counts[end];
            end += 1;
        }
        parts.push((start..end, size));
        remaining -= size;
        start = end;
    }
    parts
}

#[test]
fn keep_instruction_ranges_complete_and_ordered() {
    let split = |counts: &[usize], workers| instruction_ranges(counts.iter().copied(), workers);
    assert!(split(&[], 4).is_empty());
    assert_eq!(split(&[8, 1, 2, 5], 2), [(0..1, 8), (1..4, 8)]);
    assert_eq!(split(&[0, 0, 0], 2), [(0..1, 0), (1..3, 0)]);
    assert_eq!(split(&[9, 1], 16), [(0..1, 9), (1..2, 1)]);
}
