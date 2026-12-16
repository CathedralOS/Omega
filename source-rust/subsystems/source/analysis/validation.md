# Source analyzer validation

These checks separate the cost of ordinary compilation from the cost of
requesting advice. The test host was a shared Linux x86-64 Cloud machine
with a four-CPU quota and a 16 GiB memory limit. The compilers are development
builds. Wall times include startup, Build evaluation and dependency checking.
No application entry ran during analysis.

## Ordinary compilation

Before edits, the preinstalled compiler (unrecorded revision, binary
SHA-256 prefix `6186aca8a711f76b`) emitted Psi
for the collection sample in 13.224 s at 813 MiB peak RSS, the numerical
benchmark in 10.666 s at 840 MiB and the generics benchmark in 2.755 s at
407 MiB. Use the matched builds below for comparisons.

Reproduce in the respective checkouts with `mbx build -p omega`.
Use zsh 5.9's `TIMEFMT='%*E %M'` for elapsed seconds and peak MiB,
run from the same directory and keep output files outside the sources.

```sh
time timeout -k 2s 60s env OMEGA_CACHE_DIR="$(mktemp -d)" taskset -c 1 omega --timings --stats --emit-psi "$file.psi" "$entry" </dev/null
sha256sum "$file.psi"
time timeout -k 2s 200s omega source analyze --wire "$file.omanalysis" "$entry" --details </dev/null
wc -c "$file.omanalysis"
```

Use a new absolute cache directory per compile. A preliminary comparison
against one populated cache skipped resolution and typing in the baseline
while the changed compiler repeated them. The table uses three matched
pairs per workload, alternating which binary ran first, pinned to CPU 1.

| Workload | Baseline wall s, median (range) | Changed wall s, median (range) | Median peak RSS, MiB before / after | Psi bytes | SHA-256 prefix |
| --- | ---: | ---: | ---: | ---: | --- |
| Generics | 3.780 (3.432–5.544) | 4.183 (4.049–11.389) | 319 / 318 | 1,185,434 | `008760eb9bed525c` |
| Graph | 6.427 (4.717–12.064) | 5.036 (4.744–5.617) | 344 / 350 | 1,586,038 | `eb1269ef022249e0` |

All six outputs per workload had the same SHA-256 digest. Work counters
matched exactly, including kernel verifications (1,188 and 1,020), join
preparations (155 and 95) and lowered machines (105 and 95). No invocation
requested a wire report. On the invalid sample
`samples/spec/language/array_element_default_domain/invalid_local/build.omg`,
baseline emission and source analysis both returned 1 with identical
diagnostics for the unproved postcondition at `main.omg:14:17`. No wire
file appeared on failure.

A single warm repeat of Generics with each compiler's own populated
directory skipped resolution and typing in both binaries. The CLI
reported 232,196 and 230,212 KiB peak RSS respectively and the same
manifest. Wall medians on fresh directories moved in opposite directions.
The broad ranges on a shared host do not resolve small regressions.
Isolation rests on [the call path](origins.md). The data cannot exclude
changes in binary layout or cache behavior.

## Inputs and counting

The Omega tree starts at `ca06db0de8b83d5c3eb1c8453f775b03542c4aa4`.
Measurements used the baseline compiler and the CLI at `0eb906d267a`
before grouping equivalent findings from shared control cycles. Their
binary SHA-256 prefixes were `1e4734b4e123f493` and `976cf2957fe6eb49`.
The other two checkouts were available locally and unchanged.

| Workload | Entry relative to checkout, append `/build.omg` |
| --- | --- |
| Generics | `tools/bench/workloads/generics_heavy` |
| Collection | `samples/programs/collections/open_address_map` |
| Numerical | `tools/bench/runtime/numerical` |
| Game | `samples/programs/games/score_tracker` |
| Compiler | `source/application` |
| Interpreter | `source/subsystems/interpreter` |
| Graph | `source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/egraph` |
| Membership | `source/subsystems/compiler/psi/semantics/proofs/membership_facts/inputs` |
| Dependency closure | `source/subsystems/package-manager/dependencies/graph-closure` |
| Allocation library | `source/library/allocation` |
| Squalr CLI and scanning | Squalr-Omega `a69cc151fd49846c36214fc84d7d4254bfea5b46`, `squalr-cli` and `squalr-engine-scanning` |
| Prism CLI and frame scaling | omega-prism `5351a9ec9ed99149f0cc87ff6fb4c31eb585ec60`, `cli` and `tests/frame/scale/bench` |
| Prism HLS | `tests/containers/hls` in the same Prism checkout |

One cycle here means one cyclic strongly connected component, even when
several loops share it. Type and machine counts describe the Psi inventory.
Only records with resolved layouts and loops meeting each rule's evidence
requirements can produce advice. Densities use 1,000 physical lines in
selected non-toolchain Product sources, including imports. Two roots can
share dependencies, so summing their results can double-count code.

## Default reports

These are individual source invocations with full detail and binary output.
Other builds, tests and analysis runs shared the machine and the default
cache. Membership, Dependency closure and Prism HLS ran at niceness 8.
Treat the times as observations of end-to-end cost on this host. The count
triplet gives padding, sparse fields and allocation sites in that order.

| Workload | Lines | Types | Machines | Cycles | Counts | Per 1k lines | Wall s | RSS MiB | Report bytes |
| --- | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| Generics | 234 | 58 | 103 | 36 | 0/0/0 | 0 | 2.205 | 351 | 112 |
| Collection | 5,369 | 57 | 80 | 12 | 0/0/0 | 0 | 19.970 | 807 | 112 |
| Numerical | 32,969 | 83 | 510 | 73 | 0/0/0 | 0 | 10.518 | 808 | 112 |
| Game | 28,103 | 63 | 339 | 32 | 0/0/0 | 0 | 8.959 | 668 | 112 |
| Interpreter | 43,935 | 260 | 1,196 | 323 | 1/1/0 | 0.046 | 29.635 | 1,064 | 632 |
| Graph | 2,928 | 36 | 94 | 19 | 0/0/0 | 0 | 2.500 | 451 | 112 |
| Membership | 658 | 23 | 16 | 10 | 1/0/0 | 1.520 | 5.383 | 431 | 402 |
| Dependency closure | 1,827 | 45 | 36 | 24 | 1/0/0 | 0.547 | 6.033 | 364 | 388 |
| Allocation library | 5 | 1 | 0 | 0 | 0/0/0 | 0 | 1.903 | 347 | 112 |
| Squalr CLI | 229,448 | 1,173 | 12,261 | 2,576 | 3/2/0 | 0.022 | 183.95 | 4,140 | 3,346 |
| Squalr scanning | 72,410 | 268 | 2,165 | 591 | 0/0/0 | 0 | 31.234 | 1,351 | 112 |
| Prism frame scaling | 27,868 | 64 | 154 | 13 | 0/0/0 | 0 | 8.543 | 835 | 112 |
| Prism HLS | 37,851 | 175 | 872 | 124 | 2/0/0 | 0.053 | 31.768 | 957 | 618 |

The initial full compiler run hit the 200-second limit at 4,273 MiB.
Prism CLI hit the same limit at 5,178 MiB. These runs and the interpreter
and Squalr CLI runs also had an 8 GiB virtual address limit. Incomplete
runs count as missing data. All completed default rows above reported
zero exact duplicates. The Squalr review below found repeated advice
across distinct machine entries.

Longer retries removed the virtual address limit and used the first
shared-cycle grouping build (binary SHA-256 prefix `b1a9cf3b850fa53f`).
The compiler timed out at 780 seconds with 10,801 MiB peak RSS. Prism CLI
timed out at 620 seconds with 11,131 MiB peak RSS. Neither produced a
report. These costs include compilation on a busy host. They do not
isolate the cost of the rules or establish coverage of either full root.

The allocation package root published no machines. It provides no evidence
about callers of generic allocation routines. Squalr scanning succeeded
from source. On its saved Psi file both the baseline `psi inspect --artifact`
and the new `source analyze --artifact` refused unresolved structural store
backing in `seed_each`, block 5, operation 4. This existing admission failure
prevents a standalone threshold sweep there.

Six default findings were checked manually against their source.
`MembershipRow`, `GitExactRevisionResult` and HLS `Request` each interleave
two eight-byte fields and three single bytes. HLS `Object` adds a 16-byte
span. The first three move from 40 to 24 bytes and the last from 56 to 40.
The interpreter's `PsiHostRunResult` also moves from 56 to 40 bytes.
All five have 14 interior and seven trailing padding bytes. The sixth
observation matches `psi_wire_codec.omg:562`. The reset loop writes only
the eight-byte `requirement` field in each 1,272-byte provider signature.
It visits just 32 entries and only runs under a guard. Treat this as a
likely low-priority suggestion. None of these six observations was false,
but that does not estimate the value of the suggested changes.

The Squalr CLI review found three consistent padding observations.
Two request types place presence markers next to their values, which
keeps related fields together for human readers. Their potential 40- and
16-byte savings should be weighed against that convention. The third
record, `ResolverDecodeFrame`, interleaves flags and 64-bit indices.
The two sparse rows both describe a single 16-entry reset at
`debugger_service.omg:1823`. Each iteration writes one flag and one
count in a 102,984-byte element. This is a real direct-access pattern,
but the short reset is weak evidence for a storage change. The initial
report counted the same access under two machine entries, leaving one
redundant recommendation despite zero exact duplicates.

An independent Linux native probe imported the real `MembershipRow` from a
scratch copy of `membership_inputs.omg`. It used the example below with 32
elements, one call and `formal_id` at index 31. Putting `formal_id` and
`domain_id` first reduced the checked array size from 1,280 to 768 bytes
and ELF writable bytes from 1,328 to 816. Both files were 4,296 bytes.

See the [allocation experiment](allocation/allocation.md#native-claim-experiment) for
a separate measurement of repeated activation requests versus shared storage.

## Threshold sweep

Reanalyze the saved baseline artifacts with
`--artifact file.psi --details --min-padding 8 --min-padding-percent 10 --min-element-size 32 --max-access-percent 50`.
For Graph, Generics, Collection, Numerical and Prism frame scaling, the
relaxed thresholds gave 2, 1, 0, 2 and 1 padding findings respectively
and no additional sparse findings. Each saving was eight bytes.
The benchmark console paths alone contributed three of six findings,
including `ConsoleChunkWrite` in two distinct reports. The default 16-byte
cutoff avoids this repeated dependency advice at the cost of missing
smaller array elements.

At the same relaxed thresholds, source analysis of Squalr scanning yielded
four layout findings and five sparse observations. Manual review traced the
latter to just **two** loops in `pointer_scan_results.omg` at lines 540
and 582. Multiple machine entries share the same count-field read. The
records occupy 32 and 56 bytes, below the default 64-byte minimum.
The stricter cutoff avoids advice about these small records even though
the two loops have direct fractions below or equal to 25%. An additional
run with the initial shared-cycle grouping change (binary SHA-256 prefix
`b1a9cf3b850fa53f`) gave a byte-identical 2,017-byte report with zero
duplicates removed. The conservative whole-body comparison did not
collapse these three redundant rows. No positive allocation site surfaced
in the completed rows above. Retain the inclusive request threshold until
larger workloads can calibrate it. The activation fixtures provide separate
positive evidence.

The source-aware grouping also checks for a unique file at the reported
path and matching location, evidence and classifications. A repeat of the
relaxed scanning command at `8f2565ff34d` (binary SHA-256 prefix
`efbfef74264adedf`) produced four layout findings and one sparse finding
per reviewed loop. The report dropped three duplicate rows and occupied
1,785 bytes. This run took 29.949 seconds at 1,488 MiB peak RSS.
The same binary reran the full Squalr CLI with default thresholds. It
kept all three padding observations and a single sparse row at
`debugger_service.omg:1823`, removing one duplicate. That gives 0.017
findings per thousand lines. The 3,264-byte report took 119.69 seconds
at 4,184 MiB peak RSS. Both repeats retained the original type, machine
and cycle counts. Cache state and competing work varied between runs.

For example, `enode.omg` in Graph interleaves one byte, four 64-bit fields
and two bytes. Moving `kind` immediately after `imm` in a scratch copy
left one finding (`Rewrite`) on the same relaxed settings. An independent
native probe imported each version of `ENode` into the example below,
used 32 elements and read/wrote `imm` at index 31 once. The checked
sizes were 48 and 40 bytes per node, and 1,536 and 1,280 bytes for the
arrays. The ELF writable segment fell from 1,584 to 1,328 bytes. Both
executables occupied 4,296 bytes. The probe measures a type from a real
package in isolation. Compatibility with every client of the public
declaration and application performance remain untested.

## Independent field-order experiment

This synthetic Linux x86-64 pair isolates data placement. Use the Build
bindings from `samples/spec/layouts/mixed_width_record_padding_geometry/local`
with the application name `geometry` and this `main.omg`.

```omega
data Row { first: u8; red: u64; second: u8; green: u64; third: u8; blue: u64; }
data Rows { values: [Row; 1024]; }
machine read_last(rows: @Rows) -> u64 { rows.values[1023].blue }
machine check_last() crashes? Trap {
    mutable rows: Rows;
    rows.values[1023].blue = 99u64;
    let last: u64 = read_last(@rows);
    transition last == 99u64 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
machine main() crashes? Trap {
    transition { _ -> repeat(100000u64) }
    machine repeat(remaining: u64) requires remaining > 0 terminates by remaining crashes? Trap {
        check_last();
        transition remaining > 1 {
            true -> repeat(remaining - 1),
            _ -> {}
        }
    }
}
```

In the second copy, put `red, green, blue` first, followed by
`first, second, third`. The first report measured 21 interior padding
bytes and proposed this order for 16 bytes of savings. The second
reported no finding. Compile each in its own directory.

```sh
timeout 30s omega build --target linux_x86_64 --build-dir out build.omg </dev/null
readelf -Wl out/omega-program
objdump -D -b binary -m i386:x86-64 --no-show-raw-insn --start-address=4096 out/omega-program
time timeout 5s taskset -c 1 out/omega-program </dev/null
```

The paired programs came from the baseline compiler. After one warmup
each, nine pairs alternated launch order on CPU 1 of a Xeon Platinum
8573C. All runs exited successfully. Time includes startup. Disassembly
confirmed a 100,000-iteration call loop, zeroing of the complete array per
call and a checked readback. The smaller frame needs four fewer page probes.

| Quantity | Alternating | Grouped |
| --- | ---: | ---: |
| Native row size in bytes | 48 | 32 |
| 1,024-row array in bytes | 49,152 | 32,768 |
| ELF writable segment in bytes | 49,232 | 32,848 |
| ELF file in bytes | 4,520 | 4,472 |
| Code from file offset 4,096 in bytes | 424 | 376 |
| Static instructions | 89 | 80 |
| Median process wall time in ms (range) | 290 (285–327) | 215 (200–276) |

Separate copies checked each size with `size_of` by subtracting the
expected and queried unsigned byte counts in both directions. Both yielded
byte-identical native code to their respective unasserted versions.
Expecting 32 bytes for the alternating row failed native constant checking
with a difference of −16. Portable Psi emission accepted this control.
An advisory report cannot replace native admission.

The test changes field order only. It includes stack initialization and
readback, and deliberately magnifies the cost of initializing the complete
array. The writable segment measures reserved bytes in the image. Static
instruction counts include alignment instructions and the entry stub.
No heap requests occur in either version. No memory bus counters were
available, so no physical bandwidth or cache improvement is inferred.

## Where the time goes

On the four completed real roots below, planning and publication accounted
for 98.43% to 99.64% of the command timer. Even the largest successful
run here, the Squalr CLI, spent only 58.85 ms in the inspection of checked
Psi. Dropping its input alone took 1.69 s. Start by measuring work inside
publication when investigating end-to-end costs. Include Build evaluation
for projects such as Prism HLS, where planning and publication took
comparable time.

These measurements used the [stage trace](README.md#diagnosing-a-slow-report)
at `14f4e5cf3ae` on base `b4f7551a1c5` (development binary SHA-256 prefix
`507035f068072363`). They reuse the Omega, Squalr and Prism input revisions
and paths listed above. Each source command ran once, sequentially, on the
same four-CPU, 16 GiB Cloud host after builds and tests finished. Runs
used the default cache, a fresh wire destination and redirected text output.
The limits were 150 s for Membership, Interpreter, HLS and the claim loop,
350 s for Squalr, 620 s for Prism CLI and 780 s for Compiler.
The claim loop is a positive synthetic control at
`source-rust/application/tests/fixtures/analyze/allocation/loop/main.omg`.
No times below measure an application entry. The four real wire reports
matched the previous analysis byte for byte, using the source-aware
grouping result for Squalr.

```sh
TIMEFMT='process wall=%*E rss_mib=%M user=%U system=%S'
{ time timeout -k 5s "${limit}s" omega source analyze "$entry" --timings --details --wire "$name.omanalysis" </dev/null >"$name.txt" } 2>"$name.log"
```

All stage times are milliseconds. Total includes timing overhead. Process
peak RSS in MiB comes from zsh. It includes publication and runtime memory.

| Input | Plan | Publish | Inspect Psi | Release | Encode | Write | Render | Total | RSS MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Membership | 204.150 | 976.610 | 0.163 | 5.036 | 0.012 | 1.264 | 0.075 | 1,187.434 | 424 |
| Interpreter | 2,881.283 | 12,188.489 | 7.462 | 84.337 | 0.019 | 1.716 | 0.074 | 15,163.547 | 1,111 |
| Prism HLS | 9,029.743 | 9,580.925 | 5.651 | 48.124 | 0.060 | 7.247 | 4.801 | 18,677.079 | 1,113 |
| Squalr CLI | 7,902.894 | 101,905.425 | 58.852 | 1,693.084 | 0.365 | 2.964 | 0.469 | 111,564.510 | 4,161 |
| Claim loop | 163.144 | 565.723 | 0.183 | 6.440 | 0.039 | 1.522 | 0.035 | 737.199 | 390 |

The next table breaks down Inspect Psi. Layout and cycle discovery are
shared costs. The last three values give peak working vector capacities in
bytes for padding, sparse access and allocation, in that order.

| Input | Layout | Control flow | Padding | Sparse | Allocation | Assemble report | Peak rule scratch bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Membership | 0.029 | 0.043 | 0.016 | 0.011 | 0.018 | 0.033 | 179 / 288 / 0 |
| Interpreter | 0.264 | 2.751 | 0.107 | 0.866 | 1.194 | 2.189 | 8,250 / 608 / 0 |
| Prism HLS | 0.185 | 1.808 | 0.138 | 0.194 | 1.080 | 2.041 | 7,287 / 384 / 0 |
| Squalr CLI | 1.261 | 20.169 | 0.884 | 4.967 | 19.457 | 11.201 | 94,392 / 982 / 0 |
| Claim loop | 0.079 | 0.046 | 0.011 | 0.001 | 0.027 | 0.009 | 1,132 / 0 / 224 |

Squalr had 12,261 control graph queries and 2,576 cyclic components. The
allocation rule visited every component and built the claim index once.
It found no matching site and its index stayed empty. The control loop
produced two findings and a 224-byte claim index. These measurements show
the cost of detection. They cannot establish how useful the rule will be
in a production workload with many claims.

### Whole applications

The full Prism CLI ended with status 1 at 618.71 s and 13,667 MiB peak
RSS, just inside the 620 s limit. Planning took 22.170 s. The final marker
was `analysis begin publication`. The compiler refused uncovered Trap
routes in `prism_dsp`, including the call to `widen_i16x4` in
`dsp/transform/dct8.omg:353:13` and the operation in `fold_lanes` at
`dsp/checksum/crc32.omg:44:11`. No rule ran and no wire report appeared.
This identifies the stage on this revision. The earlier timed-out binary
had no stage markers.

The full Omega compiler reached its 780 s limit with status 124 and
10,921 MiB peak RSS. Planning finished in 32.702 s. The publication marker
remained open at termination, accounting for roughly 747 s after planning.
No inspection began. Neither full root contributes a finding count or an
estimate of the cost of running the rules on its complete module. Separating
checking, lowering, proof search and portable publication within that
interval would require finer compiler measurements.
