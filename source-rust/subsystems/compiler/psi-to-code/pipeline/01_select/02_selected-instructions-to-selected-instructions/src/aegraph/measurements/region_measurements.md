# What instruction selection misses at region boundaries

Prism often computes a sum once and uses it across a boundary. Moving the boundary in a controlled example left the instruction count unchanged. Separating a shift or copy cost an extra instruction. The [opt-in lookback](#implemented-lookback-on-2026-12-11) now recovers those instructions without moving loads. The [runtime comparison](#windows-x64-runtime) found no clear speedup. This gives little reason to widen the [dynamic programming search](../README.md) further.

The original trace inputs were the Squalr scanner harness (`7bca9ab7b97`), Prism codec harness (`bb030746276`) and the Omega compiler CLI at `bd4ae415fd15b`, built with the instrumented Rust driver on Windows on 2026-12-11. These measure selection while compiling the harnesses and the whole self-hosting application. They do not measure application runtime or the compiler compiling itself a second time. Arm is a macOS cross-build. The traces precede the final rebase.

## How often can the selector choose a better plan inside a region?

The [bounded exhaustive check](../tests/dag_oracle.rs) minimizes the sum of reachable instruction latencies, charging a shared instruction once. It considers at most 32 classes and 4,096 combinations. A miss means the selected graph costs more than that minimum. This check says nothing about schedule order, copies, pressure, throughput or regions outside those bounds.

| Input | Graphs solved | One instruction | With alternatives | Beyond bounds | Misses among checked |
| --- | ---: | ---: | ---: | ---: | ---: |
| Squalr x64 | 3,649 | 2,235 | 111 | 0 | 0 |
| Squalr Arm | 3,369 | 1,823 | 113 | 0 | 0 |
| Prism x64 | 24,775 | 14,008 | 1,957 | 212 | 0 |
| Prism Arm | 25,042 | 13,777 | 1,869 | 48 | 0 |
| Compiler x64 | 549,376 | 369,279 | 80,948 | 2 | 0 |
| Compiler Arm | 571,906 | 384,575 | 48,831 | 2 | 0 |

Across all six builds, 1,177,853 of 1,178,117 solved graphs fit the bounds. Every checked plan matched the minimum.

## Which computations get separated?

Count distinct same-block producer-to-consumer pairs from eligible instructions, excluding copies and constant materializations at either end. The cross-region fraction uses only pairs with both ends eligible. Show excluded consumers separately because an operation such as a store cannot become a pure graph node just by moving a boundary. The last column counts producers other than copies and constants with at least two eligible consumers, at least one across a cut. That count includes eligible copy consumers. It includes producers with additional excluded uses. These producers can already be computed once and passed across the cut in a register.

| Input | Within | Across | Across / eligible | To excluded | Shared across |
| --- | ---: | ---: | ---: | ---: | ---: |
| Squalr x64 | 111 | 54 | 32.7% | 300 | 2 |
| Squalr Arm | 120 | 54 | 31.0% | 406 | 1 |
| Prism x64 | 18,153 | 7,304 | 28.7% | 6,719 | 1,766 |
| Prism Arm | 19,375 | 6,896 | 26.2% | 8,466 | 1,629 |
| Compiler x64 | 34,495 | 17,401 | 33.5% | 125,626 | 904 |
| Compiler Arm | 30,059 | 9,802 | 24.6% | 110,952 | 1,094 |

Across all six builds, 41,511 of 143,824 eligible pairs (28.9%) crossed a boundary. That percentage measures separation. It says nothing about how many instructions the compiler could remove.

Squalr x64 had 486 crossings before filtering. Of those, 315 went from one copy to another. In Prism x64, after filtering, the first separator was `AddressOffset` on 2,805 crossings and `Load32Frame` on 1,582. On Arm it was `Load32Frame` on 1,829 and `BitwiseXorI64Immediate` on 1,337. There can be other barriers between those endpoints. Removing the first one alone may accomplish nothing.

Prism had 186 x64 and 264 Arm instances of a wrapping sum with six eligible consumers across a cut and no other same-block consumers. The two most frequent eligible consumers of a separated wrapping sum were add and XOR. That makes the six-use benchmark below more representative of Prism than a multiply with two possible fusions.

The Windows compiler trace had 4,640 constant-to-multiply crossings whose first separator was a 64-bit load. It also had 25,754 wrapping multiplies with exactly two excluded consumers and no eligible ones. Across all wrapping multiplies, 30,096 pairs ended at `ByteViewAddress` and 27,270 at `LoadIndexed`. The indexed case combines these patterns. It moves a base-pointer load across the constant 8, then passes a single scaled index to two indexed loads. The trace counts these patterns separately and does not establish that all three occur together. On Arm, the two most frequent excluded consumers of multiply-add were address offsets (19,729) and 16-bit loads (12,038).

## What a boundary costs in the model

For a second measurement, take the pure instructions of one block in their original order, keep uses by excluded instructions as required outputs and solve the joined graph in private scratch. Stop before emission. Include only multi-region blocks with a solved graph per region, at most 128 pure instructions, single-definition inputs and no flag-reading select. This leaves out some of the largest blocks in Prism.

Score both sides as summed node latency plus one per unavoidable output copy (external result or repeated output). A lower score can come from removing copies, folding an operation, sharing a result or dropping a temporary output. Replay relaxes implicit-register constraints and ignores exact placement, overlapping live ranges, spills and the final profitability check. In particular, a load may depend on a value that the joined plan would compute too late. **A cheaper replay is a lead to investigate.** It provides neither a legal schedule nor a runtime estimate.

| Input | Multi-region blocks | Replayed | Cheaper | Costlier | Net units saved | Split units | Reduction on replayed blocks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Squalr x64 | 842 | 764 | 127 | 0 | 169 | 3,559 | 4.75% |
| Squalr Arm | 650 | 566 | 110 | 0 | 170 | 3,130 | 5.43% |
| Prism x64 | 4,245 | 2,736 | 343 | 0 | 469 | 19,260 | 2.44% |
| Prism Arm | 4,272 | 2,744 | 381 | 0 | 665 | 23,390 | 2.84% |
| Compiler x64 | 84,150 | 60,791 | 4,811 | 0 | 6,567 | 317,009 | 2.07% |
| Compiler Arm | 87,257 | 68,314 | 4,810 | 0 | 7,911 | 396,358 | 2.00% |

Across the six runs, the joined graphs saved 25,980 latency units but required 10,029 more output copies. Counting copies cuts the apparent saving to 15,951 units out of 762,706 (2.09%). The 10,582 cheaper blocks were 7.8% of the 135,915 replays. This pooled result mostly reflects the compiler.

## Reproduce the synthetic cases

The table below records the original local-only selector. Run the same commands on the new selector to compare with the [fold results](#implemented-lookback-on-2026-12-11).

The [paired benchmark](../tests/region_benchmarks.rs) runs the real function optimizer on selected instructions. Move the independent separator before the producer so it can be optimized with its eligible consumers. Both variants use the separator's result and compute the same value.

```text
sum  = left + right
word = load64(address + 8)    // AddressOffset followed by Load64
repeat three times
    word = word + sum
    word = word XOR sum
return word
```

The Arm-only case substitutes an immediate XOR for the address and load. The long case appends 15 more groups with fresh sums, leaving just the first group split. The copy pair models Squalr. The shift pair is a positive control for a lost fold.

```text
mbx test -p selected-instructions-to-selected-instructions --lib region_benchmarks
mbx test --release -p selected-instructions-to-selected-instructions --lib time_region_boundaries -- --nocapture
```

After rebasing on `c13dfb271b8c7`, I measured median microseconds per function on an i9-12900K using 11 batches of 256 fresh functions in a release build without tracing. Timings include optimization and any rewrites, with construction, cloning and verification outside the timer. Both target models run on this Windows host. Short timings are sensitive to core placement and system load. Use the instruction counts to identify missed folds. Read paired columns as **together / separated**. Counts are selected instructions in the block body before register allocation.

| Target | Case | Input | Output | Selector µs |
| --- | --- | ---: | ---: | ---: |
| x64 | Copies | 4 | 2 / 3 | 5.04 / 6.08 |
| x64 | Shift | 3 | 2 / 3 | 5.77 / 4.74 |
| x64 | Indexed | 6 | 5 / 6 | 7.82 / 8.63 |
| x64 | Sum × 1 | 9 | 9 / 9 | 5.55 / 7.88 |
| x64 | Sum × 16 | 114 | 114 / 114 | 29.64 / 28.46 |
| Arm | Copies | 4 | 2 / 3 | 9.41 / 6.93 |
| Arm | Shift | 3 | 2 / 3 | 6.29 / 6.09 |
| Arm | Indexed | 6 | 5 / 6 | 7.52 / 8.23 |
| Arm | Sum × 1 | 9 | 9 / 9 | 4.83 / 5.61 |
| Arm | Sum × 16 | 114 | 114 / 114 | 24.30 / 26.19 |
| Arm | Immediate XOR | 8 | 8 / 8 | 4.75 / 5.80 |

Repeat the first test command with `--features dag-profile -- --nocapture` to see the traces. The separate profiling run confirmed that each pair creates one more region. In the indexed case, both indexed loads remain outside the graph. Moving the base-pointer load separates the constant from the multiply, whose result still has two uses. Each target kept one extra instruction in the separated copy, shift and indexed cases. The one-group Prism pair scored 7 either way. The long pair scored 112 either way. Keep these as controls when testing changes. Any claim about faster generated code still needs native timings and spill counts.

## Reproduce the application traces

The historical run built the Rust driver with the opt-in `dag_profile.rs` region trace. Run one native build per manifest and target with a fresh output directory. Redirect stderr to a separate file per build. The default build compiles out the profiler, including the oracle and the replay.

```text
mbx build --release -p omega -p selected-instructions-to-selected-instructions --features selected-instructions-to-selected-instructions/dag-profile
target/release/omega build --target <target> --build-dir <fresh-directory> <manifest> 2> <trace>
```

Use `windows_x86_64` and `macos_arm64`, and set `OMEGA_LIBRARY_ROOT` to the checkout's absolute `source/library` path. For the compiler use `source/application/build.omg` directly. For each [pinned app](../../../../../../../../../../tools/bench/apps.json) copy `main.omg` and `build.omg.tmpl` from `tools/bench/pillars/{squalr,prism}/omega` to a scratch directory. Save the template as `build.omg` after replacing `@@HARNESS_DIR@@` with the absolute path to `tools/bench/runtime/harness` and `@@SQUALR_OMEGA_DIR@@` or `@@PRISM_DIR@@` with the matching checkout root. Use forward slashes.

Group rows beginning with `DAG ` by their second field. Every row counts a compiler visit, including repeated code and libraries. Rows may interleave across workers.

| Row | Fields after the row name |
| --- | --- |
| `block` | Body instructions, eligible instructions, regions, regions rewritten. Excludes empty blocks, terminators and settlement blocks. |
| `settlement` | Body length of a block skipped for boundary settlements. |
| `graph` | Region length, classes, outputs, classes with alternatives, shared internal results, peak live, longest chain, selected work, minimum work or −1 when outside the oracle bounds. Regions with no live output skip extraction. |
| `choice` | A different reachable node was chosen by the second pass. Pairs of tree and chosen values for summed work, scheduled internal nodes and estimated peak live registers. Excludes output copies and runs before the legality and emission checks. |
| `edge` | Category (0 within a region, 1 across regions, 2 to an excluded instruction), producer, consumer, first separator or `-`. Count each producer once per consuming instruction in the same block. |
| `fanout` | Producer kind and distinct consumer counts in categories 0, 1 and 2, for producers used by at least two instructions. |
| `excluded` | First matching diagnostic category and instruction kind. The categories summarize properties of excluded instructions. |
| `joined` | Split work, split copies, joined work, joined copies. Compare the first pair's sum with the second pair's sum. |
| `fold` | Producer kind and number of instructions eliminated compared with local selection. Available with the lookback change. |

## Implemented lookback on 2026-12-11

An independent load prevented the selector from folding a shift computed just before it into an add just after it. The optional `region-lookback` feature is disabled by default. The [visibility check](../analysis/visibility.rs) now lets the consumer compare an extra plan. It includes the last instruction in the preceding pure region and keeps all intervening instructions out of the graph.

```text
offset = index << 2
word   = load64(pointer)
return word + offset
```

The load keeps its ID, operands and position relative to other memory operations. Arm can emit a load followed by a shifted add. If the load uses `offset` as its address, the shift must stay. The [tests](../tests/region_benchmarks.rs) also keep a shared definition live when a later region needs it.

The producer must be an unchanged, eligible scalar copy, constant, shift, mask, zero extension or wrapping arithmetic instruction. All uses must be in the consumer region. Inputs must have one definition and cannot be edge arguments. Only specific scalar loads, address operations and immediate bitwise operations may intervene. The check excludes calls, stores, flag dependencies, constrained operands and edge transfers. Existing emission checks still protect live implicit registers. The winner must emit fewer instructions than the two local plans combined, with no increase in modeled latency or new scratch registers. A failed trial discards its tentative IDs and registers. No work moves across blocks.

The diagnostics still describe the original partition. A `DAG fold` row identifies the absorbed instruction kind and the reduction in selected instructions relative to the local plans. Downstream rewrites, register allocation and encoding can erase that difference.

On both targets the separated copy and shift cases fell from three to two selected instructions, and the indexed case fell from six to five. This matches the counts with the producer and consumer together. The six-use Prism cases stayed at 9 and 114 instructions. The Arm immediate XOR case stayed at 8.

### Cost of the extra search

For each separated input, I reran the release benchmark with the feature off and on after rebasing onto `c21ae224cab32`. Each entry is median selector time in microseconds per function over 11 batches of 256. Both models ran on the same Windows host.

| Separated case | x64 off | x64 on | Arm off | Arm on |
| --- | ---: | ---: | ---: | ---: |
| Copies | 6.12 | 7.60 | 5.94 | 7.55 |
| Shift | 6.05 | 8.37 | 4.63 | 8.07 |
| Indexed | 8.46 | 11.20 | 8.75 | 10.84 |
| Sum × 1 | 6.74 | 10.06 | 5.70 | 8.40 |
| Sum × 16 | 26.41 | 51.91 | 25.18 | 47.97 |
| Immediate XOR | — | — | 5.53 | 8.28 |

The long case nearly doubled in cost because the trial solves the consumer region twice. This is a local cost on an intentionally eligible input. The fraction of whole-build time spent here remains unmeasured. Keep the feature off by default until a cheaper test can predict useful folds and a benefit survives code generation.

### What survived code generation

Across the two pinned application harnesses, 82 accepted folds removed 90 selected instructions. Both Squalr builds saved one instruction per fold (2 x64 and 7 Arm). Prism saved 31 instructions from 31 folds on x64 and 50 from 42 folds on Arm. Of the 82 folds, 42 absorbed a wrapping multiply. The Windows app hashes for both variants matched between the instrumented study revision and the current test revision.

The final section sizes measured with `llvm-readobj --sections` tell a different story. These are the unrounded PE `.text` virtual size and Mach-O `__text` size in bytes, including padding. Arm was cross-compiled only.

| Build | Local regions | With lookback | Change |
| --- | ---: | ---: | ---: |
| Squalr x64 | 95,774 | 95,774 | 0 |
| Squalr Arm | 71,744 | 71,744 | 0 |
| Prism x64 | 764,258 | 764,274 | +16 |
| Prism Arm | 584,812 | 584,828 | +16 |
| Compiler x64 | 13,893,320 | 13,893,448 | +128 |
| Compiler Arm | 11,000,556 | 11,000,476 | -80 |

Squalr x64 was byte-identical. Prism x64 had 171,900 disassembled instructions on each side after filtering out `nop*` and `int3`. Using the same filter, the x64 compiler went from 2,838,144 to 2,838,148 instructions. These are static counts, including cold paths. Smaller selection plans did not reliably yield smaller code.

### Windows x64 runtime

**No demonstrated speedup.** The two byte-identical Squalr binaries differed by 1.5% in the timing harness. Prism's medians differed by 0.1% and the compiler's ranges overlapped (624–735 ms and 613–690 ms).

| Workload | Local regions, median ms | With lookback, median ms | Change |
| --- | ---: | ---: | ---: |
| Squalr, six scanner cases | 255.73 | 252.00 | −1.5% |
| Prism, five codec cases | 1,579.48 | 1,581.24 | +0.1% |
| Omega-built compiler, 280 project checks | 639 | 634 | −0.8% |

On an i9-12900K, I discarded an initial run that overlapped builds. One identical Squalr case varied by 18%. After builds finished, I pinned the harnesses to logical CPU 2 and ran six rounds in baseline, candidate, candidate, baseline order. Each column is the median of 12 sums of kernel times per application. Work and checksums agreed throughout.

Squalr ran all six defaults. Prism used the `prism_v1` 1080p image and ten-second 48 kHz stereo inputs with `png_enc 10`, `png_dec 20`, `webp_dec 5`, `jpeg_dec 10` and `flac_enc 10`. Decoding the encoded PNG and FLAC with FFmpeg reproduced the originals. PNG and WebP decodes matched the raw input.

For the compiler, sort the `build.omg` paths under `samples/programs/{algorithms,arithmetic,basics}`, excluding paths containing `invalid` or `negative`. Both compilers produced identical diagnostics on the 46 projects, accepting 28 and rejecting 18. Repeat the 28 accepted paths ten times per `batch-check` invocation. After one warmup per binary, alternate the order for 12 measurements per binary. These are process wall times including launch and the timeout wrapper. All 280 checks passed each time. This measures the generated compiler running checks. It excludes Rust compilation and a full compiler rebuild.

### Which changes reached the measured code?

The [lookback experiment](https://github.com/CathedralOS/Omega/pull/13298) counted the producer brought into view. For example, a `WrappingMultiplyI64` row can mean that the multiplication remains and its output copy disappears.

```text
local                  with lookback
temp = a * b           word = load(p)
word = load(p)         result = a * b
result = temp
```

I repeated the two Windows Prism traces with `RAYON_NUM_THREADS=1` so that the rows from different blocks could not interleave. Both builds reproduced their respective SHA-256 hashes from the timing study. All 21 blocks with a multiply fold had a multiply feeding a copy across a load. Seven other folds named a copy and two involved a constant feeding a copy. On Arm, comparing the final Prism disassemblies found 21 places where a multiply and its neighboring load swapped order. All 21 multiplies remained. Eighteen pairs retained identical operands and three changed registers. The [following rewrites](../../selected_rewrites/vector_promotion/vector_promotion.rs) also simplify multiplies, propagate copies and eliminate dead values before allocation. Assigning every lost saving to register allocation would require separate observations at those boundaries.

For the x64 programs I compared the `llvm-objdump -d --no-show-raw-insn` instruction streams. I used CDB breakpoints on changed instructions in the saved before and after executables, with a control breakpoint at program entry. Debugger runs measure visits only. They contributed no timings.

- Squalr's identical executables gave different times in every round. The size of that variation is specific to this run.
- In Prism, removing padding left four sites with a change in instruction count. PNG encode and decode, WebP decode and FLAC encode reached none. JPEG decode reached the site saving one move and the site adding one move 11 times each, including setup. Both versions produced matching output hashes on all five inputs.
- In the compiler, the mnemonic diff excluding padding marked 125 old and 129 new instructions. The 280 checks reached 24 old and 23 new sites. Counting hits on those instructions for one pass over the 28 accepted projects gave 4,966 and 4,893. The difference of 73 visits is a count for those sites only. Matching mnemonics can still use different operands, and a load, a move and a multiply have different costs.

The static evidence and coverage give little reason to expect a measurable speedup on these inputs. The timings alone cannot resolve a sub-percent difference on this host.

### Repeat the comparison

Keep a separate copy of each driver and use fresh output directories with the same manifests as in the [trace instructions](#reproduce-the-application-traces). For fold counts add `selected-instructions-to-selected-instructions/dag-profile` to the enabled features. Leave tracing off for timings.

```text
mbx build --release -p omega
mbx build --release -p omega -p selected-instructions-to-selected-instructions --features selected-instructions-to-selected-instructions/region-lookback
mbx test --release -p selected-instructions-to-selected-instructions --lib time_region_boundaries -- --nocapture
mbx test --release -p selected-instructions-to-selected-instructions --lib --features region-lookback time_region_boundaries -- --nocapture
```

The measurements used the Rust compiler at `2033e8dcc054c` and the same revision with the lookback enabled, before the final rebase and feature gate.

The pinned app harnesses need explicit CPU guarantees after the CPU policy change in [#13017](https://github.com/CathedralOS/Omega/pull/13017). For both Windows builds add `use {omega}/language/core/hardware/x86_64.omg as x86;` and set slots 0 through 5 of `builder.cpu_features.windows_x86_64` to individual `Guaranteed` entries for `Avx2`, `Fma`, `Sse4_2`, `Pclmulqdq`, `Ssse3` and `Sse4_1` on a host providing them. The [policy fixture](../../../../../../../../../application/tests/fixtures/cpu_features/positive/mixed_policies/build.omg) shows the syntax. Only the scratch manifests changed.

The x86-specific calls in both pinned harnesses fail source checking on current Arm targets. The Arm app comparison therefore uses the original `bd4ae415fd15b` study inputs and driver with and without the selector change. It measures cross-compiled output only. Both compiler targets used `2033e8dcc054c` as their baseline.
