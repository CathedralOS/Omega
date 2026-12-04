# Measurements

Summaries of measured runs. A run folder holds a `README.md` that states what was measured, at which
revision, and the headline numbers.

Raw run data does not belong in git: CSV, JSON, logs, per-fixture output, archives, patches and probe
scripts stay out. `cargo xtask check-rules` (`tools/xtask/src/rules.rs`) rejects a pull request that
adds a file here other than a `.md` file of at most 300 lines. Commit the summary, then link raw data by a pinned commit or
record where it is kept, with its hashes, in the summary itself. A claim note is
no place for it: notes are dropped when their claim ends.

Every raw file that earlier runs committed was removed in one commit. Its parent, `6e5131c510b9`, still
holds all of it: browse [wiki/drafts/measurements at that commit](https://github.com/CathedralOS/Omega/tree/6e5131c510b9e6227b4592652c9a5a39e350a970/wiki/drafts/measurements).
Links from the summaries to those files point there. A plain file name in a summary that is not a link
names a file in the run folder at that commit.

## Writing a public compiler report

A reader should be able to tell what changed, what still fails, and how to check the result. A short dated report can answer each of these questions in order.

| Question | Include |
| --- | --- |
| What can a programmer do on this revision? | A concrete program, its expected answer, the observed answer and the target. Link to the source at the measured revision. |
| What would have caught a mistake? | The expected result of a one-change control and the actual outcome. Say where the expected answer came from. |
| What is still open? | Wrong diagnostics, skipped cases, untested targets and assumptions that matter to the claim. A proof names the property, its assumptions and the artifact a reader can check. |
| How fast was it? | Use a release-profile compiler and runtime-input workloads for throughput claims (not constant-input optimizer subjects). Name the timed operation, build profile, host and cache conditions, and separate a compiler build, compiling the program and running the native binary. |
| Can another reader repeat it? | Exact revision, repository commands (`mbx xtask sample-gate`, `omega build --compare-tests`, `omega-bench`), inputs, raw evidence location and digest. For a speedup, measure both revisions on the same workload and host, check output each time and report the paired differences. |

The standardized pure-Omega Psi compiler benchmark runner lives in [tools/bench/README.md](../../../tools/bench/README.md) (`suite/v1`, two-pass OS wall/CPU/RSS + `--timings-tsv` stage throughput and `diff`). For paired A/B executable comparisons and HTML charts from retained journals, see [tools/benchmark/README.md](../../../tools/benchmark/README.md). Keep the summary in a dated folder here and share raw outputs separately.

- [Public compiler report (2026-12-01, `macos_arm64`)](public_compiler_report_2026_12_01/README.md):
  release-profile compiler and runtime-input measurements, Stage 06 view-index
  diagnostic repair (`samples/cli/facts/core/length/invalid_*`), open progress
  workload failures, and exact repository replay commands.

## Records without a run folder

- [Exact declaration lookup during typing](declaration_lookups_2026_11_14.md):
  bounded tiny-body scans, retained binding/field relationships, measured
  preparation/reuse costs, source-query counts and correctness limits.

- [checked_provider_linear_result_qualification_2026_10_13.json](https://github.com/CathedralOS/Omega/blob/6e5131c510b9e6227b4592652c9a5a39e350a970/wiki/drafts/measurements/checked_provider_linear_result_qualification_2026_10_13.json):
  qualification of linear provider results on `linux_x86_64`, producer `8be2e4cc7d33` on base
  `1b5cc675a718` (baseline `9dd545defbc0` refused with "provider structural result disagrees with its
  boundary requirement"). Native and Terminal agreed on 7 engine fixtures, 5 of 5 source negatives were
  rejected, 40 of 69 broader source fixtures were rejected with 0 lost successes, and an independent
  review approved the tree. It was re-qualified after integrating main.
- [reference_custody_join_cost.json](https://github.com/CathedralOS/Omega/blob/6e5131c510b9e6227b4592652c9a5a39e350a970/wiki/drafts/measurements/reference_custody_join_cost.json):
  compile time of two indexed-array fixtures at 2, 8 and 32 elements on macOS 26.5.1 arm64 (base
  `a195e6cdf066`, 2026-10-05) and Windows AMD64 (base `0b9891fafba9`, 2026-10-12). Compile time stayed near 3.9 s (float-record fixture, 2 to 32 elements) and 1.6 s (reference-array
  fixture, 2 to 8) on macOS; Windows read 14.5 s and 8.0 s. The profile did not show a superlinear custody join.
  The probe also exposed a frame-planning defect that kept a link register live in a call-free body,
  which was repaired; the 32-element reference-array build was refused by that defect.
