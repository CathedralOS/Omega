# Measuring a compiler change

For standardized compiler stage-throughput and scaling benchmarks (`suite/v1`),
use the pure-Omega Psi benchmark runner in [tools/bench/README.md](../bench/README.md).
It runs two-pass uninstrumented + `--timings-tsv` measurements directly through
`omega run` and supports stage-by-stage `diff` on `# omega-bench-results/1` TSV
files.

The Rust `omega-bench` crate in this directory remains for paired A/B executable
comparisons (`compare`, `suite`), journal validation (`validate`, `show`,
`check`, `history`), HTML charts (`chart`), and OS profiler captures (`profile`).

## Paired A/B comparisons (`omega-bench`)

Run `omega-bench chart <run-directory> <new-file.html>` to plot a completed comparison. The command verifies the journal and opens no new compiler processes. The chart shows each baseline and candidate together, with separate scales for elapsed time, total process CPU time, and any child-reported work. Each complete series includes the median paired difference and its bootstrap interval.

Use `omega-bench compare <plan.json> <new-directory>` to compare two executables on one declared program. A compiler measurement includes process startup, compilation and publication. The runner executes each native output separately and checks its exit status, stdout and stderr against the plan.

Set `measurement.stage_timings` to `false` for an uninstrumented compiler comparison. Omitting the field preserves stage timing collection in existing plans. To benchmark the Build entry point, put `"build"` first in each command's `arguments`. The plan supplies the source, library, target and output directory.

Run `omega-bench profile <plan.json> candidate stages <new-directory>` on the same input to locate the work. Open `stages.html` in the result directory for the command timeline, gaps and stage durations.

Set `measurement.cold_client_root` to the common ancestor of the working directory, declared inputs and library for a cold comparison. Each warmup, measured sample and stage profile copies the declared inputs and library into a fresh project, preserving their relative paths.
