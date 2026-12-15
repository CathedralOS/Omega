# Build experiment record

Copy this record to the run directory. Fill the plan before seeing the candidate results. Keep a row for failed, incomplete and discarded runs. Use explicit units and mark missing values unknown.

## Plan

- **Decision** — command, target workload, cold or warm definition, absolute limits or relative improvement, repeat count, allowed regressions and stop conditions.
- **Inputs** — compiler commits and diffs, application tree and entry point, library root and revision, dependency identities, target, validation and optimization policy.
- **Environment** — machine, OS, CPU quota and affinity, memory limit, workers, compiler toolchain, profile, codegen flags, allocator settings and cache directories.
- **Hypothesis** — observed critical path or live owners, current gap, estimated removable cost, one proposed change, predicted counter movement and a result that would refute it.
- **Controls** — accepted input, one changed premise, expected refusal including location and status, representative workload and matching output policy.

| Pair and order | Variant | Cache | Exit | Wall s | CPU s | Peak RSS KiB | Join s | Handoff s | Publish s | Inspect ms | Counter | Evidence path |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 first | baseline | | | | | | | | | | | |
| 1 second | candidate | | | | | | | | | | | |

Save build commands, raw logs, artifact hashes, diagnostic comparisons and the peak's owner evidence beside the rows. If profiling changes the executable, label those runs diagnostic. If experimenting with a trained compiler, record the training command, profile hash and matching LLVM tools. Check for discarded profile data. Retrain after a material source or toolchain change.

## Verify the effective setting

For each changed option, check what the tool actually applied. Use its configuration report or an independent counter that distinguishes the intended values. Record the default as well. If the check fails or cannot distinguish the values, mark the comparison unresolved. Keep the logs, correct the setup and repeat the whole pair.

For example, set `compiler` to the absolute path of an Omega binary linked with mimalloc. This Linux probe checks how the allocator parses a size. The example value is for testing only. Save the log and require a zero exit status before proceeding.

```bash
(
  set -eu
  log=$(mktemp)
  printf 'Configuration log %s\n' "$log"
  timeout -k 2s 20s env MIMALLOC_VERBOSE=1 MIMALLOC_MINIMAL_PURGE_SIZE=2MiB \
    "$compiler" --version </dev/null >"$log" 2>&1
  grep -Ex "option 'minimal_purge_size': 2048 KiB[[:space:]]*" "$log"
)
```

A bare `2048` can mean bytes and produce a report of `2 KiB`. Use explicit units, carry the verified setting into the timed command and leave diagnostic verbosity off during timing. For settings applied only during a build, probe the relevant build path.

## Capture a source publication

Run from a pinned application checkout inside an acquired worker. Set `compiler` to the absolute path of the saved profiling binary, `entry` to the selected Build file and `limit` to the agreed wall limit in seconds. The [publication guide](../../../../wiki/development/publication_costs.md#collect-a-trace) gives the opt-in build and emitted Psi commands. For native builds or compiler construction, substitute the actual requested command and its own stage timers.

This Linux example uses Bash and zsh. Give each trial a fresh directory. The shell records elapsed seconds, user and system CPU seconds, and the timed command’s peak RSS in MiB. For a multiprocess build, measure the job's simultaneous peak separately. Do not sum per-process peaks. Convert units consistently. Use a KiB-resolution process monitor when a rounded value could change a verdict.

```bash
: "${compiler:?set compiler}" "${entry:?set entry}" "${limit:?set limit}"
run=$(mktemp -d) || exit 1
export run compiler entry limit
export OMEGA_LIBRARY_ROOT="$PWD/source/library" OMEGA_CACHE_DIR="$run/cache"
status=0
zsh -c '
  TIMEFMT="wall_s=%E user_s=%U system_s=%S peak_mib=%M"
  time timeout -k 5s "${limit}s" "$compiler" source analyze "$entry" \
    --timings --details --wire "$run/report.omanalysis" \
    </dev/null >"$run/output" 2>"$run/stages"
' 2>"$run/resources" || status=$?
printf '%s\n' "$status" >"$run/status"
printf 'Evidence in %s\n' "$run"
cat "$run/resources"
grep -E 'join dependency Builds|Open / dependency handoff|analysis end (build_plan|publication|inspect_psi)' "$run/stages" || true
test "$status" -eq 0 && test -s "$run/report.omanalysis"
```

Read the status even if there are timings. For unchanged source correspondence, compare reports with `cmp "$baseline/report.omanalysis" "$candidate/report.omanalysis"`. Compare emitted Psi separately with identical emission options. For proof counts select the same Product on both sides. For refusals, verify the failing stage, reason, source span, exit code and absence of a new artifact. For a warm pair, prime each variant separately and retain its own cache while writing observations to fresh output directories.

## Check the worker budget

Before building a scheduling change, replay one representative trace on paper or with the existing profiler.

1. Record when each job becomes eligible, opens, starts work, finishes and releases its inputs. Mark why the group waited, including dependency reads and ordered commits. Count the coordinator and nested work against the same pool when they use it.
2. Reconstruct the observed wall time first. Use intervals on a common clock. Summing overlapping job durations overstates elapsed time. Gaps between jobs can contain nested work, so verify idle time with CPU evidence.
3. Try the proposed order with the observed durations. Bound both active workers and retained inputs. A completed job waiting to commit can still occupy a slot. Preserve dependency and refusal order. Compare the estimated saving with the target gap and identify omitted costs. Only paired executions can establish a speedup.

Suppose four independent jobs each occupy one worker for 10 ms. Opening the next job takes 3 ms of CPU time on the same four-worker pool. A prediction that all five operations finish in 10 ms requires 43 ms of CPU time when only 40 ms are available. If the four jobs start together and run uninterrupted, opening must wait for a worker and finishes at 13 ms.

## Replay a populated cache

Test each variant separately in a disposable checkout or fixture. Keep the input path fixed, start a fresh process for each observation and use a new output directory every time.

1. Run accepted input A with an empty cache. Reopen that cache on A. Check the emitted bytes and proof counts. Record whether the expected stage actually hit the cache.
2. Change one premise at the same path to make invalid input B. A same-length edit helps expose size-only checks. Establish B’s refusal using a separate empty cache, then run B against A’s populated cache. Require the same exit status, reason and location, with no new artifact.
3. Restore A exactly and reopen the populated cache. Compare the result with cold A. Keep the invalidation test separate from timing trials.

If a cache key repeats with different bytes, preserve both payloads before replay. Repeat the baseline with identical settings and empty caches. Compare the first differing section and replay both stores. A single-worker control can isolate scheduling effects. Report private storage variation separately from emitted Psi and checker behavior. A required byte mismatch fails even if both stores replay successfully. If no hit is established, reuse remains unverified.

## Decide

Use the user's acceptance rule if supplied. Otherwise use these defaults for a strict performance claim.

1. Screen the hypothesis cheaply. A single observation may reject a hypothesis or justify further measurement. It cannot establish repeatability.
2. For relative comparisons run at least three matched pairs, alternating baseline-first and candidate-first. For an absolute target run at least three independent candidate trials. Predeclare exclusions, preserve all observations, and replace a contaminated pair in full. Do not retry until the fastest sample passes.
3. For lower-is-better metrics compute each pair's improvement as `100 × (baseline − candidate) / baseline` for a positive baseline. Report paired deltas, median, range and order effects. If order reverses the conclusion or the claimed effect is indistinguishable from baseline variation, mark the comparison inconclusive. Use an absolute delta for a zero baseline. A directional win needs a positive median saving and the same direction in both order groups.
4. Apply simultaneous limits to each complete trial. For a strict ceiling every required trial must pass every limit at once. Use unrounded values and the requested inequality. A specified median or percentile rule applies only to the stated metrics. Report individual misses even when a median passes.
5. Report **met** only with matching controls, required evidence and passing limits. Report **missed** for a measured breach or a semantic regression. Report **unresolved** for missing evidence or incompatible runs. If an experiment misses a target, keep any independently demonstrated improvement separate from the unmet objective.

### Worked checks

| Evidence | Expected decision |
| --- | --- |
| A cold run takes 58 s and 5,150 MiB. Another takes 64 s and 5,080 MiB. Limits are under 60 s and under 5 GiB. | Missed. Neither trial passes both limits. Five GiB is 5,120 MiB. |
| The command takes 330 s against a 300 s limit. Inspection accounts for 80 ms. | Even free inspection saves at most 0.08 s. Split planning and publication next. |
| A reader asks twice for a catalog. The second lookup is cheap. No policy is selected, but a later ABI check uses the signatures. | Keep the ABI check. Measure the cost of preparing unused service records and check every other reader before splitting the catalog. |
| A faster compiler used a different application tree after rebasing. | Unresolved comparison. Replay both compilers against a common tree and keep the merged-tree run separate. |
| A cached handoff emits an identical report but accepts the invalid input. | Semantic regression. Reject the change and trace the first invalid reuse. |
| A trained binary passes three trials while the ordinary release misses. | Report a qualified opt-in result and a missed default target. Include the build and training costs. |
| A process times out at 300 s before publication starts. | A strict under-300 s end-to-end target was missed. Publication duration is unknown. |
