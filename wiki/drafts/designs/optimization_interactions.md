# When two optimizations need each other

An unprofitable intermediate choice can be part of the cheapest result. On the [pressure study](pressure_order.md) inputs, regrouping alone saved zero spill bytes. Adding regrouping to a ready scheduler saved another 2,336. We built a bounded search that evaluates pairs even when both single changes fail to improve the input. We also checked whether the measured scheduling rule is ready for normal compilation.

**Keep the word-fold rule experimental.** The isolated compiler changed none of 64 application images. A different source transformation did help a real application. Reducing the lifetimes of already computed predicates removed four spill slots in the Windows masked-byte scanner. Its branch structure lies outside the straight-line word rule. Promoting that rule on this evidence would attribute the result to the wrong transformation.

## What to measure

For a fixed input and context, compare the original cost, the two single changes and the joint cost. Use one unit and one objective at a time. Define **extra savings** as

```text
cost(first) + cost(second) − cost(original) − cost(both)
```

Positive values mean one choice increases the value of the other. Negative values mean their benefits overlap or the changes interfere. A pair can be the cheapest choice with either sign. For example, with costs 12, 9, 8 and 7, the pair wins despite two units of overlap. The stronger test for a missed opportunity is whether neither single wins but the pair does.

The [test harness](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/pressure_order/interactions.rs) receives admissible choices in a fixed order. It scores the original, then each single and every unordered pair once. It minimizes absolute cost, preferring fewer changes and then the smaller mask. It retains neutral and harmful singles for pair evaluation. At most eight actions cost 1 + 8 + 28 = 37 evaluations. A missing measurement invalidates a comparison. A short budget prevents starting it. Either leaves the caller with the original input. No unverified combination can be inferred from two verified singles.

This is a pair search, with one specified composition order for each pair. It does not explore permutations or triples. The three-action measurement holds out the triple for comparison. A synthetic test where only the triple helps deliberately demonstrates the miss. Each evaluation also needs its own work cap. The selected-word exercise uses the existing candidate, inspection, validation and commit bounds on a fresh input, checks the rewritten function and measures the resulting peak. Separate cost replays exercise the same search over independently obtained tables. No production compiler runs multiple speculative allocations.

## Three decisions in one compiler

We crossed scheduling, regrouping and the three recovery improvements from the [allocation study](spill_scheduling.md). The earlier recovery policy disables use-sensitive pricing and completed-callee effects, and reserves direct-transfer scratch. We kept the research binary, input programs and two targets fixed. Every cell includes all twelve XOR images. Explicit bytes sum spill transfers, nonvolatile saves and restores, and ARM64 link traffic in each fold once. Text counts encoded code sections of the entire images. The x86 call and return convention adds 3,296 implicit bytes in every row.

| Recovery | Order | Spill B | Preservation incl. link B | Explicit B | Text B |
| --- | --- | ---: | ---: | ---: | ---: |
| Earlier | Fixed | 7,376 | 640 | 8,016 | 12,124 |
| Earlier | Ready | 5,840 | 528 | 6,368 | 11,136 |
| Earlier | Regroup | 7,376 | 640 | 8,016 | 12,112 |
| Earlier | Both | 0 | 96 | 96 | 8,200 |
| Current | Fixed | 3,328 | 1,472 | 4,800 | 11,136 |
| Current | Ready | 2,336 | 1,088 | 3,424 | 10,212 |
| Current | Regroup | 3,328 | 1,472 | 4,800 | 11,152 |
| Current | Both | 0 | 96 | 96 | 8,200 |

* Ready scheduling and regrouping reinforce one another. With current recovery the extra savings are **2,336 spill bytes** or **3,328 explicit bytes**. Five images have no spill improvement from either change alone and reach zero with both.
* Scheduling and allocation recovery overlap. Without regrouping the scheduler saves 1,536 spill bytes with the earlier policy and 992 with the current one. That is 544 bytes of overlap. Counting preservation reduces the overlap to 272 bytes.
* The pair of scheduling and regrouping reaches the same explicit minimum as the triple on every input. The two combined settings have identical image hashes in all twelve cases. This does not justify removing recovery from unrelated workloads.

Each of the 96 images ran on its native host. A separate instruction walk checked call order and operand coverage and counted physical transfers. All 48 current-policy image hashes matched the previous study.

## Other interactions

| Study | Cases | Extra savings positive | Zero | Negative | Only the pair improved |
| --- | ---: | ---: | ---: | ---: | ---: |
| Extraction choices and placement | 282 | 93 | 182 | 7 | 86 |
| Prism placement control | 7 | 0 | 7 | 0 | 0 |
| Constant rematerialization and range splitting | 8,160 | 407 | 6,059 | 1,694 | 54 |
| Multiply-add fusion and scheduling | 1,664 | 28 | 1,142 | 494 | 24 |
| Data layout and traversal | 630 | 114 | 345 | 171 | 41 |

These are selected regressions and finite models. They do not estimate prevalence in applications.

**Extraction and placement.** For the [tradeoff fixtures](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/byte_oracle), compare raw-minimum covers with reopening the cover choice, and stable ready order with optimized placement. The four modeled totals were 5,914, 5,454, 5,841 and 5,198 bytes. Joint evaluation saved 183 bytes beyond separate improvements. Independent cover enumeration included the recorded fallback. The seven Prism controls gave 1,909, 1,909, 1,861 and 1,861. Historical placement on those controls cost 1,907 bytes. A raw-versus-placed reversal by itself does not establish an interaction.

**Rematerialization.** Each synthetic trace has three words and one or two registers. Enumerating residency gaps and a second event-state solver agreed. In trace `AABABCBC`, the first mention defines a word and later mentions use it. With C a constant and one register, costs were 3, 3, 3 and 2 extra operations. The earlier 922 measured spill accesses and the revised 416 involved incoming values and call results. None justified literal recomputation.

**Fusion.** The small model allows a single-use wrapping product and sum to fuse. Keeping both inputs alive until the sum can increase pressure. Forcing fusion raised modeled peak in 256 cases and total cost in 86. A second solver verified all four minima for each instance. Unfolding a memory operand into a separate load is a different issue. In the nine Windows folds, 139 folded reads already saved instructions, a benefit that disappeared when scheduling and regrouping removed the reads.

**Layout.** Two Omega record geometries were evaluated using cold fully associative 64-byte cache lines and two independent calculations of misses. With 8,192 sparse keys, 512 lines and eight interleaved lanes, field separation and contiguous traversal gave 8,192, 8,192, 8,192 and 1,024 fills. Of the 41 pair-only wins, both single changes were neutral in 18. In the other 23, one single change made the result worse. In 24 cases both single choices helped but their combination erased the gain. One four-line example gave 224, 28, 32 and 224 fills. These are simulated line fills, without hardware timing claims.

## Production qualification

We screened 32 additional [sample programs](../../../samples/programs/) on Windows x86-64 and macOS ARM64. All 64 fixed and combined image pairs were byte-identical. The existing rule proposed no change. This rules out using the measured straight-line implementation to claim an application benefit on this set.

Only four function images spilled. The table counts static stores and reads, including mutually exclusive paths. In the original failed projections each reported clique contains more mutually conflicting domains than usable register views. The proof includes early-write conflicts. With those domains fixed, a different coloring cannot solve the problem.

| Sample | Target and machine | Stores | Reads | Spill B | Conflicting domains / views |
| --- | --- | ---: | ---: | ---: | ---: |
| Masked byte scan | Windows 1 | 6 | 4 | 80 | 12 / 8 |
| Wire protocol | Windows 196 | 1 | 8 | 72 | 18 / 15 |
| Wire protocol | Windows 326 | 1 | 5 | 48 | 18 / 15 |
| Wire protocol | macOS 196 | 1 | 2 | 24 | 9 / 8 |

The wire protocol case illustrates why this is a graph result. Recovery changed other domains as well as spilling a word. Two Windows functions each admit 16 choices for the third shortened domain when two shortenings are held fixed. A residual coloring does not establish that a replacement rewrite is legal or cheaper. All 144 static wire spill bytes remain unresolved for scheduling.

### A real opportunity in Boolean checks

The [masked-byte scanner](../../../samples/programs/text/masked_byte_scan/main.omg) computes results of parsing and scanning, then combines them in a final condition. Many of these values survive later calls. We copied the sample into a separate experiment and inserted only conjunctions of completed Boolean results or pure comparisons with saved scalar results. No parser, scan, array read or mutation moved. For example, combine the Boolean results of the first parse and mask check before scanning. Keep performing the later calls even when that conjunction is false. Short-circuiting the calls would change semantics.

| Source arrangement | Peak words | Main explicit B, static | Main explicit B, success | Windows text B | macOS text B |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original | 16 | 320 | 304 | 4,561 | 3,272 |
| Accumulate each prefix | 7 | 48 | 48 | 4,529 | 3,320 |
| Accumulate every two | 7 | 64 | 64 | 4,545 | 3,304 |
| Accumulate every four | 8 | 80 | 80 | 4,545 | 3,320 |
| One prefix after nine checks | 11 | 176 | 176 | 4,545 | 3,304 |

Main traffic sums both targets, excluding helper bodies. Three static stores to one Windows spill slot are mutually exclusive, explaining the 16-byte difference on success. Prefix accumulation saved 256 explicit bytes on the two successful entry paths. Windows text shrank by 32 bytes, while macOS text grew by 48. The full early and two-at-a-time schedules have identical peak pressure but different preservation costs. Minimizing peak alone misses that distinction.

The baseline matched the original image hashes. All five forms matched the final condition on all 8,192 Boolean vectors. Their ten native runs and ten target-specific Psi runs matched expected termination and streams. This isolates an opportunity in the sample's verification path. It does not show faster scanning, authorize moving a trapping expression or qualify a multi-block compiler rule.

### The five excluded control programs

The earlier word pass rejected these shapes. Each fixed body has a clique of 32 call-crossing domains. A residual coloring after removing ten whole domains on ARM64 or twenty on x86-64 matches the observed spill count in that projection.

* **Wrapping sum and product with policy helpers.** Keep producer order and consume a term earlier. Product needs no operand permutation. Both change the interleaving of helper calls with producers. Only the corresponding total, effect-free operations with proven behavior could be moved this way.
* **Wrapping subtraction, direct and via helpers.** Keep the first operand fixed and the partial always on the left. The rest subtract a modular sum, so they may be permuted. The test planner now handles direct unsigned 64-bit wrapping subtraction. Its independent checker requires each left input to stay fixed, compares producer identities and rejects a right-nested chain. The helper variant still needs the call proof. Exact, checked, saturating and floating-point subtraction are excluded.
* **Shared parity.** Preserve the endpoint XOR for its second use in OR. Fold the interior terms separately, then join the two results. A single-use fold matcher cannot erase the shared endpoint value.

On separate source alternatives, all ten images removed their spills. Explicit stack traffic fell from 3,760 to 80 bytes. The 4,080 implicit return-address bytes stayed constant. Fold text fell from 10,698 to 9,596 bytes, though register moves rose from 685 to 894. Independent arithmetic checks used 1,025 inputs per program. Native and Psi executions checked the embedded test input. These are source counterfactuals. The new subtraction planner is separately unit-tested and was not installed in the measurement compiler.

### Cost and release decision

For eight application samples on both targets, two rounds reversed treatment order and disabled full capture. All 64 timed builds matched the corresponding hashes. The median paired whole-build change was +0.66%, ranging from −31.79% to +33.01%. Total elapsed time was 88,374 ms fixed and 86,630 ms with the no-match rule. This evidence is too noisy to bound small overheads, and it covers no successful application rewrite. The offline pair search is outside these timings.

Normal compilation keeps [exact Build selection](../../spec/build/optimizations.md#exact-selection) unchanged. The planner, validator and search are test-only. Promotion would require a named rule with explicit applicability, work and proof custody, independent validation of the full control-flow rewrite, and repeated application measurements of both accepted and declined cases. The most promising next candidate is scheduling already computed predicate values without moving their producers or rebuilding expressions across mutations.

### Rechecking register assignments

The [independent assignment replay](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/home_assignment/compute/research/solver/replay.rs) checked 244 captures. The 64 fixed application images contain 2,930 final assignments. Of these, 2,915 matched a proven restricted minimum, six had a cheaper legal assignment and nine exhausted the 8,192-node search budget. Every combined application result matched its fixed counterpart, including the witnesses. The earlier 908 minima describe a different workload set.

At equal preservation cost, the six witnesses satisfy eight additional copy preferences across blackbody band radiometry, expression parsing, matrix multiplication and maze flooding. The hand-written scanner prefix on ARM64 separately leaves three such preferences unsatisfied beyond the minimum. On the pressure inputs, all 240 current-recovery assignments matched their minima. Earlier recovery left one preservation gap and six oversized instances. The [eight new regression cases](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/tests/fixtures/allocation_research/positive/structure/interaction_gaps.csv) preserve the original constraints and cheaper homes. These are gaps in the assignment objective. Emitted move counts and spill bytes require separate measurements.

### Keeping failed attempts replayable

The ARM64 scanner also exposed a capture defect. One of the 75 register domains in an intermediate attempt had no candidates. Joining empty lists with spaces and reading them back with whitespace splitting erased that domain and shifted the IDs of later domains. The research writer now records an explicit dash, matching the virtual graph. The reader preserves blank tokens in older multi-domain captures. A completely empty legacy field is ambiguous, so the reader treats it as zero domains and the graph cross-check still rejects a different count. No production allocation constraints changed.

To replay the recorded allocation inputs and exercise both encodings, point the following test at the extracted archive.

```sh
OMEGA_REPLAY_DIR="$PWD/runs" timeout 1650 mbx test --release -p selected-instructions-to-bound-framed-machine --features allocation-research --lib research::solver::replay:: -- --nocapture < /dev/null
```

## Replication

The application screen used the archived pressure experiment at `bace1d92a0da63083326dc946d6b4c1f85f0a661` (compiler SHA-256 `4A8BBD76E53D3E58C14730FA74BF43557489C86F72A4CD934C6DD44C0E5A990B`) and samples from `c6919d9ae09feae49e9bb721962831c3e1c72123`. The [previous study](pressure_order.md#replication-and-limits) gives the measurement build commands. Use fresh build directories per treatment. For earlier recovery set `OMEGA_RESEARCH_ISOLATED_RECOVERY`, `OMEGA_RESEARCH_IGNORE_RELOADS` and `OMEGA_RESEARCH_RESERVE_DIRECT_SCRATCH` to 1 together. Unset all three for current recovery. These controls belong to the isolated research binary.

The independent replay in the test build reads one whitespace-separated case per line. Give a label, expected winning mask, then four or eight integer costs in increasing mask order. For the pressure comparison, bit 0 schedules, bit 1 regroups and bit 2 switches recovery. The eight-cost sample below is also built into the unit test.

```text
pressure 3 7376 5840 7376 0 3328 2336 3328 0
```

```sh
timeout 1800 mbx clippy -p selected-instructions-to-selected-instructions --all-targets -- -D warnings < /dev/null
timeout 1500 mbx test --release -p selected-instructions-to-selected-instructions --lib < /dev/null
OMEGA_INTERACTION_REPLAY="$PWD/replay.txt" timeout 1500 mbx test --release -p selected-instructions-to-selected-instructions --lib pressure_order:: -- --show-output < /dev/null
```

The study archive contains 10,995 replay rows. These comprise 10,743 model cases, 36 three-action tables and 216 conditional pair comparisons from the same 96 pressure images. Different objectives and contexts on the same image are repeated measurements, not independent programs. The repository tests require no archive for the built-in examples.
