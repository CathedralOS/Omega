// Runs independent checks on the worker budget and returns their results in input order.

/// Return freed worker-thread allocator pages to the OS at a streaming wave boundary.
pub fn purge_phase_memory() {
    worker_budget::purge_phase_memory();
}

/// Fewer items than this stay on the calling thread, where starting workers
/// would cost more than the checks themselves.
const PARALLEL_ITEMS: usize = 16;

/// How many workers `map_in_order` uses for `item_count` items.
pub(crate) fn workers_for(item_count: usize) -> usize {
    if item_count < PARALLEL_ITEMS {
        1
    } else {
        worker_budget::current_workers().max(1)
    }
}

/// Checks every item and returns the results in input order, whichever worker
/// ran them. `new_worker` prepares the scratch that one worker reuses, so a
/// check must not let earlier items change its result.
pub(crate) fn map_in_order<Item: Send, Worker, Output: Send>(
    items: Vec<Item>,
    new_worker: impl Fn() -> Worker + Sync,
    check: impl Fn(&mut Worker, Item) -> Output + Sync,
) -> Vec<Output> {
    map_with_workers(items, new_worker, check, workers_for)
}

/// Map independent, already batched work such as Psi wire pages in input
/// order. Each batch is large enough to schedule even with few siblings.
pub fn map_batches<Item: Send, Output: Send>(
    items: Vec<Item>,
    work: impl Fn(Item) -> Output + Sync,
) -> Vec<Output> {
    map_with_workers(
        items,
        || (),
        |(), item| work(item),
        |count| worker_budget::current_workers().min(count),
    )
}

fn map_with_workers<Item: Send, Worker, Output: Send>(
    items: Vec<Item>,
    new_worker: impl Fn() -> Worker + Sync,
    check: impl Fn(&mut Worker, Item) -> Output + Sync,
    workers: impl FnOnce(usize) -> usize,
) -> Vec<Output> {
    if workers(items.len()) > 1 {
        use worker_budget::prelude::*;
        return items.into_par_iter().map_init(new_worker, check).collect();
    }
    let mut worker = new_worker();
    items
        .into_iter()
        .map(|item| check(&mut worker, item))
        .collect()
}
