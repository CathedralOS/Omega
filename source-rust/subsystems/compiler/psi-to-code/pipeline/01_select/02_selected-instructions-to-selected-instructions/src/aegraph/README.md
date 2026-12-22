# Choosing when to share an intermediate value

The [placement and matrix results](measurements/placement_measurements.md) cover the complete generated scalar family and 33 application builds per architecture. The [byte benchmark](measurements/byte_measurements.md) compares the extractor's proposal with the retained sequence. It counts unknown encodings and unresolved placements separately. Selection charges temporary copies for external outputs before it commits a rewrite.

The independent placement replay tracks scalar and SIMD register banks separately. A write can destroy a raw input only within its own bank. When a placement needs scratch storage, the replay prices each saved value with its bank's copy instruction and checks the resulting order against the recorded lifetimes. An unknown required price, inconsistent bank or exhausted search leaves the placement unproved.

A multiply used twice can be computed once or folded into two instructions. The best choice for a second value in the same block can be different. The extractor compares complete schedules even when all paths rejoin at a single output. The [stage entry](../../optimize_selected_instructions.rs) runs the surrounding rewrites. The [graph pass](mod.rs) builds, rewrites and extracts each eligible region.

A required output already pays for its computation. For example, when both `value * 24` and `base + value * 24` escape on x86-64, one immediate multiply can feed an ordinary add. A shifted add that also needs a separate `value * 3` instruction pays for that instruction if the shifted add is its only user. The reuse pass counts distinct selected parents, so using the same value twice in one instruction does not make it free.

For otherwise equal byte costs, the selector prefers to consume a proved constant as an immediate when doing so releases its register. This can avoid a preservation copy if another output reuses the input's home. The choice uses the graph's existing constant fact.

Two consumers can also drop the same intermediate together. For example, `2 * index + 1` and `2 * index + 2` can share a shift. On x86-64 a scaled address can instead produce the first output and an increment can produce the second from it. For regions with shared computations and several outputs, the extractor prices one more proposal with only required outputs available. It charges every instruction in the resulting schedule. The regression in [the byte-cost tests](tests/encoded_cost_tests.rs) checks all three scale factors and several offsets.

## Encoded size and latency

[Production F](measurements/production_f.md) follows specific decisions through spills, encoding and alignment on Dungeon and Squalr.

For scalar code the extractor [compares target encodings](../../README.md#how-the-selector-compares-encoded-sizes). The older sum-of-latency experiments below remain separate. In the rejoined scalar Arm64 diamond, two fused multiply-adds and an XOR use twelve bytes. Sharing one multiply between two adds and the XOR uses sixteen. The latter wins the latency sum by one cycle. The latency tests still measure this distinction. The production regression checks the shorter sequence and the corresponding x86-64 sharing case.

For eligible AArch64 and x86-64 SIMD regions the extractor takes the longer of the dependency path and issue time, then adds a spill estimate. Two independent i32 vector products followed by an add cost five modeled cycles on M4 and six on Neoverse V2. Fusing one product with the add forces it to wait for the other product, increasing the estimates to six and eight cycles. The Zen 4 profile prices the parallel products and add at four cycles. The [deployment profiles](../../../../../representations/selected-instructions/analyses/src/simd_cost/profiles.rs) affect ranking only. The target still determines which instructions are legal.

The graph admits untied 128-bit vector arithmetic. The [counted-loop selector](../../../../../representations/selected-instructions/analyses/src/auto_vectorize/unroll.rs) prices one, two or four vectors for equal work, including two-operand SSE and 256-bit AVX2 loops. On x86-64 it uses a shared budget of 14 vector registers for XMM and YMM values and folds each group displacement into the scaled memory access.

The [schedule walk](dp_extract/simd.rs) counts shared producers once, keeps inputs live to entry and outputs live through exit, and charges copies after placement. It uses the [same arithmetic and spill costs](../../../../../representations/selected-instructions/analyses/src/simd_cost.rs) as loop selection. The exact byte search proposes another cover. If the faster estimate wins with a larger cover, the audit reports `simd_bottleneck` and makes no claim of byte optimality.

## Checking small Arm64 schedules

When a multiply feeds two additions and the sums rejoin at an XOR, fusing each multiply-add saves four bytes. The two fused operations can also overlap. Across many independent invocations, however, they compete for multiply capacity. The [schedule oracle](schedule_oracle.rs) compares the extractor's actual proposal with the best schedule for each of two different questions.

- **When is the result ready?** Issue instructions in order. Space successive issues by the preceding instruction's reciprocal throughput. Wait for every input to be ready. Take the latest completion or end of the last issue interval.
- **How much work does each independent invocation require?** Sum reciprocal throughput for scalar integer multiply, immediate multiply and multiply-add in one group and all other operations in another. Take the larger sum. This simple model assumes the groups overlap. It omits caller dependencies and physical port assignment.

Both scores use the target table in quarter cycles and break ties by encoded bytes. Each charges the target penalty for peak live values beyond the budget in each register bank. Inputs live from entry to their last use and outputs stay live through exit. The 16-class limit is below the current Arm64 register budgets, so only the tests with smaller budgets exercise spill penalties.

The search works backwards from all outputs. It chooses one legal producer for each needed equivalence class and tries every valid order, counting shared computations once. For equal sets of defined and pending classes, it discards a suffix only when another is at least as good on every pending deadline, issue distance, work total, peak and byte count. An [independent check](schedule_oracle/tests.rs) enumerates assignments and forward orders and verifies both scores and the actual winning orders.

Exactness covers the available graph alternatives **before placement** under these two models. Copies, final register allocation, later scheduling, memory traffic and runtime call frequency remain outside the comparison. Checked arithmetic, missing prices, more than 16 canonical classes, more than 128 raw classes, roots or candidate nodes, or exhaustion of 32,768 search work units produce a skip. A partial search never reports a minimum.

Build a profiling compiler and use an application that reaches graph selection. From the repository root run

```sh
mbx build --release -p omega -p selected-instructions-to-selected-instructions \
  --features selected-instructions-to-selected-instructions/dag-profile < /dev/null
OMEGA_DAG_SCHEDULE_ORACLE=1 target/release/omega build --offline --target macos_arm64 \
  path/to/build.omg < /dev/null 2>schedule.log
grep '^DAG schedule ' schedule.log
timeout 300 mbx test --release -p selected-instructions-to-selected-instructions \
  --features dag-profile --lib schedule_oracle < /dev/null
```

Count `DAG schedule compared` and `DAG schedule skipped` separately. Each line describes one static compiler visit. A function may be visited more than once. Compare each selected score with its own `_min_quarter_cycles` field. A difference of four is one modeled cycle. The diagnostic prints the selected order and both witnesses without changing emitted code. Validate promising alternatives with separate timings for independent calls and calls that consume the previous result.

## Comparing Omega and NOLTIS on the same tiles

The [expanded study](noltis/README.md) checks exact matching and minimum cut on 16,960 graphs per target and literal family. It also measures which certificates apply to captured Omega and Squalr graphs.

An add can absorb a shift or an immediate. Choosing the cheaper form for one result can leave another result paying for a shared operand. [The paired test](noltis/noltis.rs) exposes this choice to the production extractor, a reference implementation of [NOLTIS, section 4](https://llvm.org/pubs/2008-CGO-DagISel.pdf) and the [independent byte oracle](bytes/byte_oracle.rs). All three see the same graph and alternatives. The target encoder prices each instruction with the usual fixed low registers. The verifier walks all three plans from the roots and charges each selected producer once.

The experiment measures extraction before placement. It excludes saturation, copies, fallback to the input, register allocation and final code size. The generated cases deliberately concentrate competing fusions. Their frequencies cannot estimate a win rate on SPEC CPU2006 or identify the paper's unsolved or suboptimal cases.

Each graph starts with two shifts (`a << 1` and `b << 2`) and a pair of literals from (5, 11), (5, 511) or (513, 515). Of the four possible sums of one shift and one literal, demand any subset that uses all four operands. This gives seven subsets. Independently for each operand, optionally demand its XOR with a fresh input. Only the register form of XOR is in this tile set, so each extra use forces its operand to be computed. Each sum permits a register add, add-immediate or shifted add. Three literal pairs, seven sum subsets and sixteen XOR masks give 336 cases per target. The literal widths vary the x86-64 immediate cost. All three pairs have equal costs on Arm64.

The reference runs tree DP, reconstructs the cover, evaluates every overlap against that same first cover, fixes strictly profitable cuts together and retiles. Each fusion covers just one operation below the root. Its descendants are free inputs, so Listing 3 only needs the covering instructions. Listing 4 charges each replacement at the same root, subtracting the original outside inputs. A tile already rooted at the shared node contributes its cost once and needs no cut. Figure 3 checks the published 11 to 8 example separately.

### Paired results

The first run breaks equal tree costs in insertion order (ordinary add, immediate, shifted). The second reverses that order for NOLTIS alone. Both runs use the same cases. A win means only that selector attained the certified minimum.

| Target and NOLTIS tie order | Both optimal | Omega wins | NOLTIS wins | Both miss | Exact bytes | Omega bytes | NOLTIS bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| x86-64, either | 157 | 179 | 0 | 0 | 12,968 | 12,968 | 13,744 |
| Arm64, insertion | 234 | 51 | 51 | 0 | 9,960 | 10,176 | 10,176 |
| Arm64, reversed | 285 | 0 | 0 | 51 | 9,960 | 10,176 | 10,176 |

On Arm64 all output instructions cost four bytes. In each run, each selector paid for one extra producer in 48 cases and two in three cases. Reversing the tie order moved every NOLTIS miss onto an Omega miss. For example, demand all four sums and both literal XORs (sum mask 15, XOR mask 12). The two literals already have to be materialized. Four shifted adds use them directly. Including the two XORs gives eight instructions, or 32 bytes. Omega and the reversed reference also materialize both shifts, costing 40 bytes. Requiring the shifts instead (XOR mask 3) reverses which reference order wins.

On x86-64 the 179 reference misses cost 776 bytes. Against the exact witness, 101 paid extra only for output instructions, 38 only for producers and 21 for both. The remaining 19 saved producer bytes but lost more on outputs. For the same masks 15 and 12 with literals 5 and 11, each local cut can appear to eliminate a literal even though its XOR still needs it. Both shifts become fixed. Their six and seven bytes explain the full gap from 38 to 51. With masks 15 and 15 and literals 513 and 515, all operands are required. Four long immediates cost three extra bytes each compared with using the available registers.

The test stores each case's excess over the minimum, allows production improvements and checks both reference orders. The sum mask uses bit `2 * shift_index + literal_index`. XOR mask bits in order select the two shifts and then the two literals. For every miss the test reports the difference from the oracle witness in producer and output bytes. Those two differences can offset each other. Selector numbers 0, 1 and 2 mean Omega, insertion order and reversed order.

```sh
timeout 400 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::noltis -- --nocapture < /dev/null
```


## Earlier decision

Keep local tree DP and the single sharing-aware proposal enabled. Keep `region-lookback` off by default. Defer independent per-producer search, exact production extraction and a larger set of alternatives per class.

- **Keep the local graph pass.** The Windows lexer, compiler, Squalr and Prism all had smaller code sections with local graph optimization enabled. This measures the whole pass including saturation and emission.
- **The second pass solves a real modeling error.** It recovered all 16 misses on the Arm sharing fixtures. It can also make a critical path longer. This establishes an improvement in the model. A general speedup remains unproven.
- **A wider search needs a concrete target.** First identify an executed block where a legal alternative survives emission and reduces the cost that matters there. Include output copies, peak liveness and actual spills in that comparison. If the limiting factor is latency versus throughput, expanding a search that minimizes their current score will not resolve it.

## Two cases that expose the problem

```text
product = a * b
left    = product + c
right   = product + d
result  = left ^ right
```

At revision `a6f0cbca04e54`, [Rust extraction](dp_extract/dp_extract.rs) and the [Omega package](../../../../../../../../../source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/dp-extract/dp_extract.omg) skip the reuse proposal for one output. For AArch64 with independent inputs, two multiply-adds and an XOR score 7. One multiply, two adds and the XOR score 6. The original code can already be shared. The final profitability check can keep it, so a missed proposal need not change the binary.

Now keep both adds as outputs and add two more.

```text
shifted = x << 3
third   = shifted + e
fourth  = shifted + f
```

| AArch64 choice | Sum of latencies | Instructions | Longest dependency chain |
| --- | ---: | ---: | ---: |
| Fold both | 8 | 4 | 3 |
| Materialize both | 8 | 6 | 4 |
| Materialize only the shift | 9 | 5 | 3 |
| Materialize only the product | 7 | 5 | 4 |

These are model values with no spills or copies. The lowest sum adds an instruction and lengthens the dependency chain. Measure speed separately.

## What the selector can know

The tree pass charges a child once per parent. The second pass speculates that potentially shared children are free. Both can reuse values, and both emit each reachable class once. Neither assumption forces an instruction choice. Walking every alternative can count mutually exclusive uses. Walking only the winning instructions can hide the product inside two fused instructions. Treat possible sharing as a reason to **try** a plan. Charge the actual selected instructions when comparing plans.

## Measured decision on 2026-12-11

Keep the tree pass and a single speculative pass. Skip the second pass when every class has just one instruction choice. Otherwise inspect possible reuse even with one output. In the second pass discount the latency of a potentially ready child while retaining its reciprocal throughput cost as a tie-breaker. For the current Arm table this lets the multiply be shared and both shifts be folded. The final schedule charges every selected producer once. The heuristic can still miss choices on other cost tables and graphs.

The [small-graph tests](tests/dag_tests.rs) use the target rewrite rules. They vary the number of multiply and shift uses independently from zero to three and either export the results separately or join them with XOR. They exclude empty graphs and redundant joins. The exhaustive reference walks the graph backwards, choosing one instruction per required class. It minimizes summed latency only. Its guards of 32 classes and 4,096 combinations protect the tests and impose no production search threshold.

| Input at `a6f0cbca04e54` | Regions | Regions with alternatives | Baseline misses | Revised misses |
| --- | ---: | ---: | ---: | ---: |
| Synthetic AArch64 | 28 | — | 12 | 0 |
| Synthetic x86-64 | 28 | — | 0 | 0 |
| Windows x86-64 runtime kernels | 3,046 | 152 | 0 | 0 |
| macOS Arm64 runtime kernels | 2,907 | 191 | 0 | 0 |
| Windows x86-64 codegen_heavy | 197 | 10 | 0 | 0 |
| macOS Arm64 codegen_heavy | 186 | 8 | 0 | 0 |

The synthetic AArch64 misses cost 20 summed latency units in total. The compiler traces count visits, including repeated graphs and common library code. A temporary instrumented build compared both selectors with the exhaustive reference after saturation and before emission. All 6,336 workload regions fit the bounds, 361 had alternatives and **none changed selection**. These kernels give little reason to pay for wider search. They do not establish optimality on larger applications.

A separate Omega program with runtime arguments produced a changed Arm64 binary. The body was

```omega
let product: u64 = seed *% iters;
let left: u64 = product +% (seed ^ 123u64);
let right: u64 = product +% (iters ^ 456u64);
left ^ right
```

Disassembly changed from two `madd` instructions to one `mul` and two `add` instructions. Including the bias calculations, the score fell from 11 to 10 and the body grew by four bytes. LLVM 19.1 `llvm-mca` estimated block reciprocal throughput of 3.0 → 5.0 cycles on Apple M4 and 2.0 → 1.2 on Neoverse V2. These are opposing model predictions. Arm hardware timing remains open.

### Isolating the second pass

The historical baseline above already handled some multi-output sharing. A separate [paired test](tests/dag_tests.rs) compares the tree-only pass with the production choice on the same saturated graphs. The exhaustive reference is independent of both. With the tables at `44d20d6b356e8`, tree DP missed the minimum summed work on 16 of 28 Arm graphs by a total of 32 latency units. The production choice matched all 28 minima. On x64 both matched all 28. The 16 misses and the historical 12 answer different questions.

For the Arm diamond, the tree plan has three instructions and a longest chain of four latency units. Sharing leads to four instructions and a chain of five. It reduces total work from seven to six. The mixed shift and multiply case also saves one work unit while adding an instruction and one unit of depth. The speed of either machine sequence depends on the target.

The larger [application study](measurements/region_measurements.md) checked 1,177,853 graphs against the latency reference without a miss. Of the 264 outside its bounds, 159 had no alternatives, leaving 105 with untested choices. Visits are neither unique graphs nor execution counts. These figures do not certify optimality for spills, scheduling, target throughput or final code.

## Windows runtime check

On this i9-12900K, all five Omega kernel executables had identical SHA-256 hashes across the two release builds. All five passed the native/Psi comparison on each run. The elapsed times reflect run-to-run variation. The optional Rust lexer comparator also passed and does not use the selector.

| Kernel | Baseline median (ms) | Revised median (ms) |
| --- | ---: | ---: |
| omega_lexer | 198.47 | 184.49 |
| numerical | 43.85 | 44.42 |
| aggregate_memory | 32.38 | 32.75 |
| call_heavy | 60.24 | 58.06 |
| simd | 4.47 | 5.41 |

These are three-run `runtime/v1` measurements with the compiler sources held at `a6f0cbca04e54` apart from the selector changes. Both measurements preceded the final rebase. Keep the [hardware scorecard](../../../../../../../../../wiki/benchmarks/windows_x86_64.md) as the broader baseline.

## Larger applications

The [region boundary study](measurements/region_measurements.md) measures where consumers fall outside the graph in Squalr, Prism and the compiler. It includes a cost-only replay and paired benchmarks for the patterns observed there.

## Comparing generated programs

All three modes used the same Rust driver based on `44d20d6b356e8`. The off mode skips only this graph pass. The tree mode retains all graph rewrites and reuses reachable classes once. The default mode adds the sharing-aware proposal. Table entries are unrounded code section sizes in bytes, including padding. Each hash comparison covers the entire file.

| Program | Target | Off | Tree | Default | Tree and default identical |
| --- | --- | ---: | ---: | ---: | --- |
| diamond | Windows x64 | 5338 | 5338 | 5338 | yes |
| aggregate_memory | Windows x64 | 7066 | 7050 | 7050 | yes |
| call_heavy | Windows x64 | 6522 | 6522 | 6522 | yes |
| numerical | Windows x64 | 7098 | 7098 | 7098 | yes |
| simd | Windows x64 | 7162 | 7194 | 7194 | yes |
| omega_lexer | Windows x64 | 44944 | 44416 | 44416 | yes |
| squalr | Windows x64 | 95918 | 95646 | 95646 | yes |
| prism | Windows x64 | 764786 | 761954 | 761954 | yes |
| compiler | Windows x64 | 13897864 | 13845592 | 13845592 | yes |
| diamond | macOS Arm | 5736 | 5704 | 5704 | no |
| aggregate_memory | macOS Arm | 7032 | 7016 | 7016 | yes |
| call_heavy | macOS Arm | 6616 | 6600 | 6600 | yes |
| numerical | macOS Arm | 6792 | 6760 | 6760 | yes |
| compiler | macOS Arm | — | 10988396 | 10988380 | no |

The Windows lexer had one strictly better proposal (17 → 16 latency units), yet the executable matched tree selection. No other measured Windows input chose a lower-scored proposal. All nine Windows binaries matched byte for byte between tree and default. Compilers built in all three modes gave identical diagnostics on 46 projects (28 accepted and 18 rejected).

The Arm compiler had one improved proposal (9 → 8). In `_omega_terminal_machine_7641`, the new sequence reused a register holding one for several shifted ORs. This removed one instruction (4 bytes). The remaining 12 bytes of the section difference were in the span from `_omega_byte_literal_pool` to the next symbol. The Arm compiler comparison omitted the off mode.

The Arm diamond changed from two multiply-adds to one multiply and two adds. The function grew by four bytes even though the section size stayed fixed. I cross-compiled the Arm targets on Windows. The timing models still disagree on the diamond.

### Windows execution times

These medians in milliseconds come from six rounds on a shared i9-12900K pinned to logical CPU 2. Each ordering of the three modes ran once. Within a round I summed the six Squalr cases and the five Prism cases separately. The compiler time covers process launch and 280 checks. Kernel and app timers cover the work inside the programs.

| Program | Off | Tree | Default |
| --- | ---: | ---: | ---: |
| squalr | 247.75 | 242.13 | 235.24 |
| prism | 1606.70 | 1593.06 | 1586.88 |
| compiler | 670.50 | 636.50 | 628.00 |
| omega_lexer | 207.11 | 203.06 | 199.14 |
| aggregate_memory | 38.30 | 35.86 | 35.77 |
| call_heavy | 65.23 | 63.32 | 64.74 |
| numerical | 47.85 | 48.23 | 48.87 |
| simd | 5.23 | 4.78 | 4.92 |

The two identical Squalr executables differed by 2.8% in median time, and the binary pointer scan alone differed by 6%. That variation cannot come from the instruction choices. The full graph pass reduced code size on the three large inputs. The compiler timings suggest a possible benefit from that pass as a whole. These runs do not establish a speed gain from sharing.

Use the [application workloads](measurements/region_measurements.md#repeat-the-comparison) and repeat the 28 accepted projects ten times. All 18 compiler runs passed 280 checks with identical output. For the kernels pass seed 12345 with 10,000 iterations for aggregate memory, 25,000 for numerical and 40,000 each for SIMD and call heavy. For the lexer use 400 iterations over `build.omg`, `arena_slab.omg`, `flat_ir.omg` and `program.omg` in that order under `tools/bench/runtime/corpus/compiler_snapshot/`.

### How to repeat the comparison

For the Windows SIMD and lexer kernels I copied the original `main.omg` and manifest into separate scratch directories. I made dependency paths absolute and applied the same six host CPU settings as for Prism. The unmodified manifests failed proof checking at `wrapping_mul` and `shuffle_bytes`. I excluded them from this Arm comparison. I ran each Windows kernel and the diamond through Psi and all three compiled versions with one iteration. Non-lexer inputs used seed 12345. The lexer read `tools/bench/runtime/corpus/compiler_snapshot/build.omg` using a read-only corpus mount for Psi. Each group agreed on the result. The Squalr and Prism cases also agreed on work and checksums in all three modes, with byte-identical codec outputs.

The compiler input is the unmodified `source/` tree from `2033e8dcc054c`, including its bundled library. At `44d20d6b356e8` the source failed a termination proof in `view_window` before reaching native selection. To reproduce, extract `git archive 2033e8dcc054c source` into a scratch directory, point `OMEGA_LIBRARY_ROOT` at the extracted `source/library` and build the extracted `source/application/build.omg`. This measures code generated by the Rust driver. It does not establish which rewrites the resulting Omega-written compiler performs when it compiles another program.

For the three-way comparison I used a single release driver with temporary controls. The off case returned `false` at the entry to `optimize_function_aegraph`. The tree case used `DpExtraction::solve` in place of `solve_roots`, retaining saturation, one emission per reachable class and all legality checks. The production case used the normal choice. I counted strict improvements over the tree in the `forest_score` comparison. The temporary switches are absent from production builds. To repeat with separate drivers make these two substitutions independently, build each with `mbx build --release -p omega`, and give each build a fresh output directory. Compare hashes and executable sections with `llvm-readobj --sections`. Use the [application inputs](measurements/region_measurements.md#repeat-the-comparison) and `tools/bench/runtime/{aggregate_memory,call_heavy,numerical,simd,omega_lexer}/build.omg`.

## Limits of the search

The earlier latency experiment compared summed latency plus a register penalty, then latency and reciprocal throughput. The current extractor ranks complete schedules by encoded bytes first when all legal choices have known prices. Emission separately checks legality and output copies. The [paired test](#comparing-omega-and-noltis-on-the-same-tiles) records the operations absorbed by each fusion explicitly. Extending it to arbitrary saturated graphs would require tracking that information through rewrites.

Keep loads, stores, calls, flags and trapping operations behind the existing safety boundaries. The [self-hosted target-operations pass](../../../../../../../../../source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/dp-extract/dp_extract.omg) is a separate implementation. Its multiply-add branch counts a match. Changing its counter would not demonstrate a changed instruction. Verify emission before claiming parity there.

## Repeat the checks

From a checkout with `mbx` and the Omega toolchain, run

```text
mbx test -p selected-instructions-to-selected-instructions --lib aegraph -- --nocapture
omega build --compare-tests source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/dp-extract/build.omg
mbx build --release -p omega
./target/release/xtask bench runtime --runs 3
```

The first command prints both tree-only and sharing-aware results for the same synthetic inputs. Add `--features dag-profile` before `--lib` to see a `DAG choice` line whenever the second pass changes a reachable node. The row reports work, node counts and estimated peak liveness before emission. The runtime command refers to the historical five-kernel run. For the later comparison, use the CPU settings above for the two affected kernels. To inspect the Arm case, substitute the example body in a scratch copy of `run_numerical` from the numerical kernel, compile for `macos_arm64`, and inspect the function with `llvm-objdump -d`. For the static comparison, pass just its instructions before `ret` to `llvm-mca -mtriple=arm64-apple-darwin -mcpu=apple-m4 -iterations=100` and repeat with `-mcpu=neoverse-v2`.
