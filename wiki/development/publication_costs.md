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
