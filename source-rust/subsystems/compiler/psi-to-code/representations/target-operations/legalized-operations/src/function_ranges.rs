//! Disjoint ranges for target lowering, legalization and selection.
//! The driver supplies scheduling only. Stage owners partition their inputs,
//! check the returned ordinals and interpret failures in source order.

pub trait FunctionRanges {
    fn workers() -> usize;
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

fn ordered<Workers: FunctionRanges, T: Send, R: Send>(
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
