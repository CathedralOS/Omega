# Spill traffic at allocation admission

An allocation failure may lead to several rewrites before a function receives legal homes. Counting attempted spills as generated memory traffic would overstate the cost. The `allocation-research` feature observes the final selected program immediately after allocation admission, before frame lowering, encoding and the later redundant reload pass.

The [spill and scheduling study](spill_scheduling.md) follows each admitted transfer into machine code and tests what changes when the allocator chooses different victims or the program consumes results earlier.

## Reading the evidence

An x86-64 spill search can compile the same application up to three times. Adding the
trial transfers to the final transfers overstates the cost of the published
program. With `allocation-research`, the candidate trial writes
`candidate-traffic.csv` and the ordinary trial writes `ordinary-traffic.csv`.
The same prefixes apply to all other allocation CSV files. Only the final
compilation writes unprefixed files. A failed trial may leave partial output.
The ordinary trial runs only when the candidate supplies a usable finalist.
It forces ordinary recovery for the machines under comparison, leaving the
other machines under the selected policy.

Use `omega build --timings-tsv` without `OMEGA_ALLOCATION_DIR` for a separate
timing run. The numbered native stages describe the published compilation.
The `Native spill candidate` and `Native spill ordinary` rows measure only
discarded compilations, including unsuccessful attempts. Input counts are
attempts and output counts are successful trial images. A reused candidate
appears in the numbered stages, so its separate trial row is absent. The
ordinary row is absent if the driver had no usable finalist to compare.
Use the enclosing `Native/emit` duration for the full cost, including
comparison and publication. Adding the nested rows would double count work.

Use a fresh `OMEGA_ALLOCATION_DIR` per build. Within an output body, `machine` is the numeric machine identity. A compilation can admit more than one body, so use aggregate counts across repeated identities unless the build isolates a body.

* `traffic.csv` has one row per admitted function. `spill_slots` and `slot_bytes` describe distinct spill slots and the sum of their declared sizes before alignment. Multiple victims can share storage. Count functions with measured spill traffic by selecting rows where `stores + reloads > 0`. A zero here does not prove that any given function is spill-free when `unresolved_addresses` is positive.
* `stores`, `reloads` and `spill_bytes` count static accesses to spill slots. `frame_bytes` includes those transfers and all other direct frame loads and stores. The counter recognizes the allocator's adjacent zero-offset indirect sequences when the frame address definition supplies the following access's base operand. It reports unmatched spill address computations separately. Other pointer accesses, dedicated local operations, prologues and epilogues are outside this measure. Loop trips add no weight.
* `preserved_units` counts ABI-preserved units modified according to the admitted preservation plan. It does not predict how many separate saves or restores will be encoded. `copies` counts integer, floating-point and packed register copies. `coalesced` counts copies with identical assigned source and destination views. `inserted_copies` counts copies whose instruction identity was absent from the input copy set. These include copies to satisfy fixed operands and split ranges. A later pass may remove them.
* `recovery.csv` counts transformation records appended by allocation per admitted body. A record can represent a batch of victims. A fixed occurrence pass may leave a function unchanged. Splits and rematerializations have separate counts, with runtime and pressure rematerialization grouped together.

## Masked search on Linux x86-64

The allocator can discard a better emitted score before the driver sees it.
On base `05a3a342f595` with the measurement changes above, I built all eight
subsets of the three recovery rules for [masked search](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/tests/fixtures/allocation_recovery/positive/masked_cut_9/build.omg).
All eight executables exited zero. The rows group byte-identical images.
A denotes `AdvancedSpillRecovery`, R denotes `RematerializationAlternatives`
and S denotes `SimultaneousObstructionCoverage`.

| Enabled subsets | Static spill bytes | Image bytes | Weighted spans | Loads | Stores | Critical path | Score |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| None | 608 | 7,368 | 3,530 | 820 | 1,160 | 1,940 | 22,340 |
| A | 96 | 6,968 | 3,000 | 610 | 900 | 1,840 | 18,660 |
| R, AR, RS, ARS | 48 | 7,016 | 3,090 | 590 | 880 | 1,980 | 19,040 |
| S, AS | 48 | 7,016 | 3,090 | 590 | 880 | 1,980 | 19,040 |

Spill bytes sum the final traffic rows with zero unresolved addresses.
The weighted values describe machine 1, the only spilling machine. The
ordinary values come from the paired ordinary probes. The [emitted
score](../../../source-rust/subsystems/compiler/psi-to-native/optimization_inventory.md) weights spans,
loads, stores and critical path by 4, 2, 4 and 1 respectively.

With all three rules, the candidate trial scored A at 96 bytes and 407
selected instructions, and both R and S at 48 bytes and 413 instructions.
The spill-first comparison sent R to emission. Only R and ordinary recovery
competed there. A alone earned a lower emitted score despite spilling twice
as many bytes. R and S also hide a difference in placement. Their stores
occurred in blocks 4 and 5 versus 1 and 2 in `transfers.csv`. Neither the
score nor the file size establishes which image executes faster.

Before candidate reuse, in single development builds without CSV capture, the candidate and
ordinary probes took 448,105 and 461,599 microseconds for A, and 655,631
and 372,967 for ARS. The empty subset ran neither probe. All three images
matched their corresponding capture runs byte for byte. These observations
check the accounting only. Release overhead and execution latency remain
unqualified.

To reproduce the ARS capture, start in the checkout root with a fresh output
directory. For other subsets, add one `--disable-optimization NAME` per
omitted rule. Use a fresh cache and output directory each time.

```sh
export CARGO_PROFILE_DEV_OPT_LEVEL=0
timeout 900 mbx build --locked -p omega --bin omega -p selected-instructions-to-bound-framed-machine --features selected-instructions-to-bound-framed-machine/allocation-research </dev/null
fixture=source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/tests/fixtures/allocation_recovery/positive/masked_cut_9/build.omg
run_dir=$(mktemp -d)
export OMEGA_LIBRARY_ROOT="$PWD/source/library" OMEGA_CACHE_DIR="$run_dir/cache"
OMEGA_ALLOCATION_DIR="$run_dir" timeout 150 "${CARGO_TARGET_DIR:-target}/debug/omega" build --target linux_x86_64 --timings-tsv --build-dir "$run_dir/out" "$fixture" </dev/null 2>"$run_dir/stderr"
timeout 5 "$run_dir/out/omega-program" </dev/null
sha256sum "$run_dir/out/omega-program"
```

## Reusing the selected image

The driver previously threw away a completed candidate even when no
machine changed its recovery decision. It now publishes that image with
its own receipts, optimization events and stage timings. An ordinary win
or tie on any machine still triggers publication with the per-machine
decisions. Failed probes fall back to a fresh compilation. Requests for
retained validator inputs or allocation CSVs also compile afresh.

On Linux x86-64 I compared two development builds on `05a3a342f595`,
both with the timing instrumentation and allocation research feature above.
I used the original driver publication policy for the control and enabled
reuse for the second compiler. Each pair used fresh cache and output
directories, no CSV capture and the same Build root. I alternated which
compiler ran first, starting with reuse. Every pair had byte-identical
executables, identical `optimizer:` lines and two successful executions.

| Fixture | Native compilations | Control Native/emit (µs) | Reuse Native/emit (µs) |
| --- | --- | --- | --- |
| Masked search, ARS | 3 → 2 | 1532123, 1713659, 885044, 1107313, 1124962, 1304646 | 885231, 781224, 575091, 783703, 671651, 868920 |
| Delayed reduction, A added | 2 → 1 | 124026, 121490, 129554, 85866, 232675, 123770 | 79610, 185140, 64406, 258262, 92938, 114414 |

Masked search reduced native emission time in six of six pairs. The
median of the six percentage reductions was 37.7%. Delayed reduction
had no scored finalist and removed one compilation, but only four of six
pairs ran faster. Its timing is inconclusive. These samples cover native
emission in development builds only. They do not establish a release
speedup, an end-to-end build speedup or a change in application latency.

For the second fixture, copy [delayed reduction](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/pressure_order/positive/delayed/build.omg)
and its adjacent `main.omg` to a temporary directory. Add
`Optimizations::enable(@mutable builder.optimizations, Optimization::AdvancedSpillRecovery);`
before `Optimizations::emit_report`. Run the capture command above with
`OMEGA_ALLOCATION_DIR` unset and read the `Native/emit` row from stderr.
Use source Build roots for both cases. Emitting and consuming saved Psi
on this host reproduced the default masked image instead of the ARS image.

Focused validation uses the normal worker test profile for the checker
stack test and the development build settings for the CLI checks.

```sh
timeout 160 mbx test --locked -p worker-budget -p optimization-core --lib </dev/null
CARGO_PROFILE_TEST_OPT_LEVEL=0 timeout 300 mbx test --locked -p omega -p selected-instructions-to-bound-framed-machine --features selected-instructions-to-bound-framed-machine/allocation-research --test checks timings_tsv:: </dev/null
timeout 150 "${CARGO_TARGET_DIR:-target}/debug/omega" build --compare-tests --target linux_x86_64 "$fixture" </dev/null
```

## Exact spill scheduling for one extra word

Project each block onto direct zero-offset 64-bit integer spill reads and writes. Calls, other spill accesses, spill address computations and block ends close the current window. The model treats all other operations as independent of the projected stream. A write supplies a new word. A read requires the current word. Input memory is current and every modified slot must be current again at the end.

One extra register can carry a word across requests. Each request has separate operand scratch. The objective minimizes the pair (total memory transfers, stores) lexicographically. An immediate write-through and a memory read on every demand reproduce the measured request counts and are always feasible. The model prices neither register moves nor execution latency. The extra register is hypothetical. Calls force a flush, and the model does not establish that an actual physical view can remain available between requests.

The dynamic program retains the cheapest prefix for each possible state, empty or carrying one slot clean or dirty. Equal states admit identical suffixes. A hit needs no transfer, and an overwrite replaces the previous dirty version. A miss can bypass the carry or replace it, paying to evict a dirty word in the latter case. An earlier eviction can be postponed to the first replacement or window end without increasing cost. A later overwrite of that same word can eliminate the eviction entirely. The final flush charges one store for a dirty state. This gives an exact minimum by induction over requests with linear state space in the number of distinct slots.

For example, `W7 R42 R7` needs one store and two reads under immediate write-through. Keeping 7 across the read of 42 costs one read and one final store. Replacing the carried word on every request misses that saving. The unit tests also compare all 1,024 five-request streams over two slots with an independent enumeration that permits early flushes.

`windows` counts nonempty windows. `unsupported_windows` counts windows longer than 256 requests. Only solved windows contribute to `model_stores`, `model_reloads`, `opt_stores` and `opt_reloads`. Multiply the difference in total transfers by eight for the modeled byte gap. `gaps.csv` records every strict improvement with a replayable request stream, using the spill slot's register ID after each W or R. These are opportunities in a projection. Only an independent build and execution comparison can demonstrate a saving in the final program.

Run `mbx test -p selected-instructions-to-bound-framed-machine --features allocation-research --lib traffic::` with a bounded timeout and closed stdin. The [regression fixture](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/tests/fixtures/allocation_traffic/positive/dirty_bypass/gaps.csv) uses the same format as the captured window archive.
