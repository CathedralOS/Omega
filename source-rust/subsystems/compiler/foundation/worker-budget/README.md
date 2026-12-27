# Worker budget

The CLI enters one `ExecutionBudget` per invocation. Source and native
stages share its fixed 8 MiB-stack workers through `within_budget` and
`current_workers`. Outside a pool, `within_budget` creates a single worker.
`for_host` honors `OMEGA_WORKERS`, then `RAYON_NUM_THREADS`, then available
parallelism capped at 16. Stages remain responsible for their memory limits.

Indexed iterators in [parallel.rs](parallel.rs) use the range dispatcher in
[worker_budget.rs](worker_budget.rs). It divides the input into contiguous
ranges, assigns the remainder to the first ranges, and runs the first range
on the caller. Workers accept offers through separate cache-line-aligned
mailboxes. The caller executes unclaimed ranges and joins every accepted
range before returning or propagating a panic. Collectors merge in index
order. Iterator state belongs to a range, so it never needs to be shared.

Dynamic tasks from `spawn`, `scope` and `join` use a separate queue. A waiting
scope helps only descendants to avoid re-entering a caller's lock.
Diagnostic experiments and event counts share a pool-local guard.

Run the four-worker dispatch benchmark with
`mbx test --release -p worker-budget --test dispatch -- --exact dispatch --nocapture`.
