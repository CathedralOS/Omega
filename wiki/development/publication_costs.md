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

### Separating repeated work

The machine rows `prepare_machine`, `membership_tests`, `check_joins`,
`loans`, `obligations`, `storage_checks` and `seals` follow discharge
subphases even when the slow-machine watcher is off. Units weight each
visit by the machine's obligation count at entry to the subphase. The
search and verification timers can run inside those intervals.

`[psi-06 structural]` reports the same counter format for these operations.

| Row | Work included | Units |
| --- | --- | --- |
| declarations, routed | Machine qualification and routed replacement checks | Machines |
| permission_setup | Preparing the permission graph and work list | Machines |
| closure | Descriptor closure within setup | Roots |
| access_frame | Obtaining the access list, including fallback paths | Machines |
| access_rules | Checking that list | Candidate accesses before filtering |
| caller_solve, caller_hit | Computing a subject's callers or copying a local answer | Misses or returned subjects respectively |
| history_first, history_rebuild | Initial or repeated eligible storage preparation | Flow positions |
| history_full, history_blocked | Repeated preparation when admission looked unavailable or a slot was observed without adoption | Flow positions |
| history_hit, history_save_attempt | Dependency checks and adoption, or an attempted save including lost races | Flow positions, with a minimum charge of one for a save |
| history_nested | Nested preparation or excluded local summary state | Flow positions |

History probes start after local snapshot lookup and require an attached
permission table. Workers race to publish completed histories. Capacity and
slot observations classify work at entry and do not predict the final
reservation. A nested history can also contribute to its parent's time.
Worker times include scheduling delays. Adding them or dividing by the
worker count does not recover elapsed time.

`[psi-06 search inputs]` compares the first and subsequent checks across
the release of the original accepted program. It counts distinct 64-bit
hashes in each group and later requests seen in the first group, including
repetitions. The ledger holds at most 1,048,576 hashes and reports omitted
events. Overlapping timed requests discard the comparison. Hashing precedes
the search timer. Inputs include machine and obligation numbers, goal,
ordered assumptions and axioms, unreachable values and diagnostic mode.
Numbers can recur across closures. Hash collisions, value environments,
declarations and call witnesses prevent using matches as proof of validity.

On Linux, `[psi-06 retention]` snapshots resident and peak KiB around
examination, discharge, release and optimization. Retained allocator pages
can keep RSS high after a drop. The samples describe a process, so they
cannot attribute exact bytes to individual data structures.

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

## Reducing repeated structural work

Two complete runs on the pinned compiler input above reduced publication
from 1,825.16 to 1,636.58 s. Peak RSS rose 75 MiB. The reports matched
byte for byte. These single runs compare the same profiled development
build command at `5b3a0f08b73` and `d191e39ffe3` before rebasing the
patches. They do not isolate each patch's effect. Use a 2,650 s timeout,
fresh Omega cache and no allocator statistics for each variant.

| Scope | Earlier | Changed |
| --- | ---: | ---: |
| Planning, s | 31.45 | 39.11 |
| Resolution, s | 42.49 | 55.35 |
| Lowering, s | 231.80 | 197.16 |
| Checking, s | 1,490.33 | 1,327.92 |
| Two main structural checks, s | 659.05 | 566.27 |
| Two main discharge completions, s | 516.90 | 477.94 |
| Final Product publication, s | 16.00 | 11.96 |
| Inspection, ms | 329 | 278 |
| Whole command, s | 1,865.76 | 1,685.43 |
| Process user + system CPU, s | 6,512.65 | 5,635.59 |
| Peak RSS, MiB | 13,608 | 13,683 |

GNU gprofng sampled caller lookup at 51% of inclusive CPU time during
235 s of the first structural check. Rebuilding descriptor histories
accounted for much of that time. Permission checking then retained completed
top-level histories after a repeated visit, up to 65,536 flow positions
per validation. A position can own multiple records. This bound does
not cap bytes. Reuse requires the same rows, type table and summary owner.
The receiving analysis checks callee availability and remaining depth
before accepting the history. Entry and permission decisions stay local.
The two checks still perform 833,980 searches and 826,975 verifications
in the main window in both runs.

The liveness walk now indexes the first location at each position
directly on ordinary graphs. Other locations and oversized graphs retain
sparse lookup. Results on the math kernel were mixed. Emitting Psi took
204.68 s before and 234.40 s after. A reverse-order pair under the same
20 ms sampling interval took 196.84 s after and 198.16 s before. The four
Psi files matched. Do not infer a kernel elapsed-time win from the profile.

The byte check still validates declarations and edges but builds the type
index only on a matching transfer. Its accumulated time fell from 18.98
to 0.44 worker-seconds on the compiler. Run the isolated scaling probe
with `mbx test -p terminal-semantics --lib byte_check -- --nocapture --test-threads=1`.
At 4,096 types, 2,048 no-change calls previously initialized 7 GiB of
logical slot payload on this host (eight 112-byte cells per declaration
per call). The probe now constructs none of those indexes. This measures
avoided initialization, separate from peak resident memory.

On Squalr CLI `a69cc151fd49`, using the same source analysis command with
the CLI build root, publication took 81.34 and 75.73 s. Inspection took
47 and 50 ms. Both binary reports matched. Separate `--emit-psi` commands
took 107.36 and 103.73 s and produced identical Psi with 77,652 kernel
verifications each. The remaining time in checking warrants profiling
the individual obligations. Similar block counts in a recursive component
do not prove its different entries have interchangeable assumptions.

A fresh comparison with the updated tools on `c7735c93f25` and
`f0216d19fae` found no repeatable Squalr publication speedup. Publication
took 87.536 and 87.552 s despite checking falling from 42.41 to 40.06 s.
The binary reports matched again. The two binaries came from the
feature-enabled CLI integration tests. Keep these results separate from
the earlier development build pair.
