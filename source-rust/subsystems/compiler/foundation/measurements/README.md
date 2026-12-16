# Compilation measurements

[compile_timings](src/compile_timings/compile_timings.rs) records opt-in phase durations, adding one row per stage via `record_result`/`add_completed` for the CLI's `--timings` summary. A disabled accumulator runs the same work without storing rows; the CLI handles formatting.

[Activity counters](src/compile_timings/counters.rs) track process-wide Build activations by purpose: the program's main Build and separate provider-default companions. Build evaluation increments them, and tests read them to confirm a Build ran once. These counters are diagnostic only—not per-request records, verification proofs, or atomic snapshots.

Trust reports and validation live in [realization admission](../../psi-to-code/verification/provider-correspondence/src/trust/mod.rs).
