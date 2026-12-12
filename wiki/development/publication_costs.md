# Source publication costs

A long source analysis can stop before the first rule runs. Separate Build
planning, source judgment and publication from reading the resulting Psi
before changing an algorithm. The [whole-application traces](../../source-rust/subsystems/source/analysis/validation.md#whole-applications)
place both the compiler timeout and the Prism CLI refusal inside the source
driver. They cannot distinguish proof discovery from checking.

## Measurement protocol

Use a fresh output location for each run. Keep the compiler revision,
source selection, target, library inputs and worker budget fixed between
variants. Record process wall time, user and system CPU time and high-water
RSS separately. A stage can include nested measurements and concurrent
worker time, so never add inclusive rows. Compare fully emitted Psi byte
for byte. For refusals, compare the diagnostic, its location and exit
status, and check that no artifact was emitted.

## Reuse boundaries

The [storage contract](../spec/build/compiler_storage.md) limits implicit
reuse to one invocation. Check the complete [execution context](../spec/build/scoped_execution.md#execution-contexts-and-reuse)
before sharing a result. For repeat inspection of an explicitly published
artifact, use the existing Psi reader under its normal admission rules.
The file does not vouch for its producer or restore source correspondence.

## Collect a trace

Run `omega source analyze path/to/build.omg --timings` to include the
compiler's phase rows on standard error. Open, Build and dependencies
describe planning. Product rows describe the selected input. Read
`Product/resolve`, `Product/judge` and `Product/publish` as inclusive scopes.
Inspect their subphases for ingestion, parsing, resolution, typing,
preparation, lowering, checking and encoding when the path executes them.
Deferred bodies and package handoffs can shift work between scopes.
A missing row does not establish a zero cost. For an explicit input use
`omega source analyze --artifact file.psi --timings` and separate admission
and release from inspection. Compare reports only under the same source
correspondence and grouping policy.

For live progress and finer checker counters, build a diagnostic binary.

```sh
timeout 1800s mbx build -p omega -p source-compiler --features source-compiler/publication-profile </dev/null
export OMEGA_CACHE_DIR="$(mktemp -d)"
timeout -k 5s 400s target/debug/omega --timings-tsv --stats --emit-psi "$OMEGA_CACHE_DIR/out.psi" "$entry" </dev/null 2>trace.log
```

The extra probes require both the build feature and enabled compiler
timings. A `[publication]` window reports elapsed microseconds. On Linux
with procfs it also reports process CPU ticks (divide by `getconf CLK_TCK`),
resident KiB at exit and the process high-water mark to date. Declaration
index windows include the resolution that forms the frontier or extension.
A timeout can leave a begin marker without an end. Compiler timings also
enable the normal slow-check watcher. Set `OMEGA_SLOW_CHECK_MS=0` to exclude
that watcher. Product publication ends before portable admission and
stage release, which the outer analysis publication timer includes.

`[psi-06 profile]` counts calls and sums elapsed nanoseconds on participating
threads. Use a single command with no other concurrent requests in that
process. The counters are process-wide and can overlap with one another.
Overlapping Build requests can count the same activity more than once.
Use the outer process CPU measurement for CPU time. Units describe the
input to each sampled operation, including speculative attempts.

| Row | Scope | Units |
| --- | --- | --- |
| search | Proof search including prover setup | Assumptions and axioms supplied |
| verify | Kernel verification of an obligation | Assumptions and axioms supplied |
| knowledge | Shared knowledge index construction | Knowledge rows |
| byte_changes | Byte qualification change judgment | Structural declarations in the module per call |
| structural | Structural qualification during contract preparation | Machines |
| optimize | Application of selected optimizations | Applications |

The work counters describe opportunities for reuse. They cannot show by
themselves that two queries have identical evidence, or how much memory
an operation allocated.

## Full compiler baseline

The first full trace completed source publication in 1,857.855 s. The
1,900 s command timeout fired during release, after inspecting Psi and
before writing the report. Do not count this run as a completed analysis.
The two main structural qualification checks took 699 s together.
By comparison, application of the selected optimizations took 6.578 s.
The [optimization contract](../spec/build/optimizations.md) requires a
verdict before and after transformation. Look for repeated work *within*
each judgment. Carrying evidence across the transformation is unsound.

| Scope | Wall seconds |
| --- | ---: |
| Build planning | 33.328 |
| Source publication, inclusive | 1,857.855 |
| Product resolution | 56.688 |
| Typed preparation | 11.324 |
| Lowering | 218.873 |
| Checking including optimization | 1,519.363 |
| First / second main structural qualification | 336.906 / 362.094 |
| First / second main discharge completion | 243.081 / 260.380 |
| Final Product publication including encoding | 17.535 |
| Encoding checked module | 8.178 |
| Psi inspection | 0.864 |

Reproduce on the full Compiler input from the [workload list](../../source-rust/subsystems/source/analysis/validation.md#inputs-and-counting)
at `ca06db0de8b83d5c3eb1c8453f775b03542c4aa4`. The development CLI at
`2c78b1eca36` (PR #14815, SHA-256 prefix `7fa8862789870352`) was built by
the feature-enabled CLI tests. Run from the input checkout. This was a
single Linux x86-64 process on a four-CPU quota with 16 GiB RAM, fresh
Omega cache and uncontrolled OS page cache. It used 6,114.09 user and
329.04 system CPU seconds and peaked at 13,526 MiB RSS.

```sh
export OMEGA_CACHE_DIR="$(mktemp -d)"
MIMALLOC_SHOW_STATS=1 timeout -k 5s 1900s omega source analyze source/application/build.omg --timings --details --wire "$OMEGA_CACHE_DIR/compiler.omanalysis" </dev/null >compiler.txt 2>compiler.log
```

The main checker window recorded 833,980 searches, 826,975 proof
verifications, 94,136 knowledge index constructions and 41,802 byte
qualification checks. The byte checks alone saw 49,207,042 structural
declaration entries in aggregate. That path spent 17.13 worker-seconds,
separate from the two main structural qualification windows. Its
allocation volume warrants attention but it cannot explain the 699 s.
