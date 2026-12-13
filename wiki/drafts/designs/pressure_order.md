# Beyond Optimal Register Allocation

## Eliminating Spill Traffic Through Pressure-Aware Scheduling and Algebraic Reassociation

**Across nine spilling functions, the compiler reduced 3,328 spill bytes to zero by scheduling and regrouping the same selected instructions.** On the twelve XOR images including controls, explicit stack traffic fell from 4,800 to 96 bytes. The ordinary compiler is unchanged.

A compiler can attain the best assignment for the live ranges it receives and still move far more data than the computation requires. This study asks how much stack traffic can be avoided by changing when values die. We hold the call sequence fixed, move pure operations separately from regrouping them, then measure the cost of allocating and encoding the resulting programs.

The [previous study](spill_scheduling.md) reduced the allocator's spill traffic from 7,376 to 3,328 bytes. In nine generated functions that matched a lower bound for the fixed-order, whole-domain projection. The same study rewrote source expressions by hand. Issuing ready XORs reduced the measured traffic to 2,336 bytes. Grouping them in call order eliminated the rest. Those were different input programs. The experiment here uses the same input per treatment.

## When moving an instruction helps

Consider a returned word from each of four opaque calls. The expression `((a ^ d) ^ b) ^ c` needs all four returns before its first XOR can execute. In `((a ^ b) ^ c) ^ d` every call after the first can be followed immediately by an XOR. Both expressions compute bit parity. Grouping alone leaves all four results live if the XORs still wait until the end. Scheduling alone cannot make `d` available earlier. Their interaction is measurable.

[Ravi Sethi and Jeffrey Ullman's expression ordering work](https://doi.org/10.1145/321607.321620) motivates a useful comparison. In the equal-width binary tree model, a leaf needs one register. A parent with equal child labels adds one to that label. Otherwise take the larger label and evaluate that child first. A shared expression graph adds a new constraint. Evaluating a user need not retire either operand.

### An exchange argument

Assume each operation executes once, independent of control effects. Each result occupies one word, each cut counts live words, and a result may occupy a dying input's register. Move a ready pure operation earlier when at least one input has no other unscheduled user. Until the old execution point, the new result replaces a word that otherwise had to stay live. Other words can die earlier. No cut in this interval or intervening call has more live words. Outside the interval the live sets are unchanged. This proves a pressure property in the model. Different physical register classes, flags, early clobbers and preservation costs can invalidate its use as a cost prediction.

A single-use *result* is insufficient. Let calls produce `a, b, c` in that order. Then compute `u = b & c`, `v = a | b`, `w = u ^ v` and `r = a & w`. Moving `v` before the third call leaves `a` and `b` alive as well. The peak rises from three to four. The compiler experiment rejects overlapping uses.

### Exhaustive small graphs

An independent analysis generated every connected one-shot expression graph of three through nine topologically numbered nodes under the following convention. Every node is a source or a binary combination of two distinct earlier nodes in increasing index order. The last node is the only output and reaches all nodes backwards. Node numbering is part of the instance. This gives 535 trees and 122,201 shared graphs. A subset dynamic program computes the least possible peak at each predecessor-closed subset, taking the minimum over ready extensions of the larger of the previous peak and the new cut size. A second search checked 7,655,089 legal schedules across free and sequenced source models.

| Shared graphs with sources in fixed order | Minimum peak | Peak increased |
| --- | ---: | ---: |
| Given order | 85,030 | 0 |
| Memoized tree ordering | 97,290 | 6,357 |
| Move ready single-use results | 101,103 | 2,566 |
| Also require a last use | 110,303 | 0 |
| Require a last use, allow shared results | 114,733 | 0 |

The tree rule attained minimum peak on all 535 free-source trees. In shared graphs even the objectives can conflict. With two interchangeable nonvolatile registers, charge one save and restore for each reserved register plus one spill pair per excess word at each call, restoring immediately. In 106 shared graphs no legal order attained both minimum peak and minimum pair cost. A real allocation can leave a word on the stack over several calls. We use the small model for counterexamples and count actual spill and preservation transfers separately on emitted code.

### When the graph itself may change

Now fix the order of producers. Each call adds one distinct word, can read earlier returns and contributes once to the same associative, commutative word reduction. Only the final result escapes. No algebraic cancellation, duplication or recomputation is allowed. A one-call lookahead suffices in this model.

With two or more available leaves, start a fold when one has no future use by a call, or just before a call that is the last outside user of at least two leaves. Start with a dying leaf when available. Combine the other available words, then consume each new return immediately. Break ties in definition order.

To see why, suppose there are *i* previous returns. Let *r* of them still be needed raw strictly after the next call. They must cross it. If *r < i* the remaining contributions must cross in at least one further word. The lower bound is therefore min(*i*, *r* + 1). Before starting, at most one prior leaf is outside that set for any call we let pass. Once started, an accumulator and exactly the required raw returns cross. This meets all the crossing bounds at once.

The fresh return adds one word to each crossing bound. There is another peak bound when all *i* raw words are needed by the next call or later. An earlier partial result would require *i* + 1 words before the call. Without a partial result, *i* + 1 are needed immediately after it. Starting the fold while both inputs must remain live adds a word only in this case. Other merges can overwrite a dying input. This meets the peak bound too.

For two through six sequenced calls with at most two distinct earlier arguments each, exhaustive evaluation of 19,043,170 left-fold schedules over 10,538 call graphs confirmed both minima in every graph. Waiting for a dying input without lookahead matched minimum combined cost in 9,644. The native trial takes only the simpler case without later raw uses.

## What the compiler tried

The test module in [selected instruction optimization](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/pressure_order.rs) acts on a detached selected function before register assignment. The measurement build additionally inserts it immediately before plan verification and liveness reconstruction. The [Build selection contract](../../spec/build/optimizations.md#exact-selection) requires the empty selection to be the identity. The trial adapter is outside the landed compiler. No optimization name, default, or environment switch is added to Build.

| Treatment | Input order within the reduction | Placement of reduction instructions |
| --- | --- | --- |
| Fixed | Original | Original |
| Ready | Original | Earliest legal after both definitions |
| Algebra | Sorted by leaf definition | Original |
| Combined | Sorted by leaf definition | Earliest legal after both definitions |

A single block must contain direct scalar calls and their preparation, followed by one homogeneous left fold ending in a scalar return, possibly via copies. Each operand must be a single-use 64-bit unsigned call result, directly or via one copy, or the preceding partial result. The experiment accepts bitwise AND, OR and XOR and explicitly wrapping addition and multiplication. AND was not exercised by the native probes. Bitwise operations act independently at each bit. Addition and multiplication act modulo 2⁶⁴. The proof depends on the **selected operation**. It gives no permission to discard an overflow check, reassociate floating point or change an exact source obligation.

The pass rejects branches, explicit memory access, argument stack slots, relevant ownership or continuation metadata, tied or fixed fold operands, proof obligations and control edges on the fold. An independent checker walks definitions and uses in each candidate, compares sorted producer instruction identities including multiplicity, reconstructs allowed row changes and compares the entire function before renumbering. Calls keep their operands, order, effects and contracts. The only work that can cross a call is total and effect-free. A failing call therefore retains the same observable prefix. Changed partials become instruction scratch with no stale source definition. Operation attribution, work and final result identity stay intact. The checker tests fold equivalence on admitted input. It relies on the producer for the original plan's validity.

One traversal considers at most 256 shapes and commits at most 64 changes. Inspection and checking each have a ceiling of 65,536 units charged by selected instructions and virtual registers, subject to tighter supplied budgets. The limits per candidate are 128 calls, 127 binary operations, 1,024 nonterminator instructions and 4,096 instruction and register entries together. Exhaustion leaves the remaining input untouched. Increasing either peak or total live words carried across calls rejects a candidate. Physical costs require a separate measurement after allocation.

## Native experiment

We used one release compiler, the same input for each treatment, the same allocation and spill policy, and fresh output directories for Windows x86-64 and macOS ARM64. The baseline contains 15 programs on both targets. Six are pressure generators. The other nine exercise application kernels, a bootstrap interpreter and extracted program shapes. We count each static transfer once in each straight-line fold. A store and reload of a 64-bit word cost 16 bytes together. Paired operations count both words, including reads folded into arithmetic. Explicit stack cost is spill bytes plus nonvolatile preservation plus link saves and restores. It excludes the frame reservation itself.

We compare the four **emitted** alternatives per eligible program and target, minimizing explicit stack bytes first, then spill bytes, encoded text length and treatment order in the table. This is an offline choice. Pressure is only a prefilter. We make no assertion that fewer live words always yield cheaper physical code.

### Twelve XOR folds

| Treatment | Maximum live words | Spill bytes | Nonvolatile bytes | Link bytes | Explicit bytes | Whole image text bytes summed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Fixed | 65 | 3,328 | 1,376 | 96 | 4,800 | 11,136 |
| Ready | 65 | 2,336 | 992 | 96 | 3,424 | 10,212 |
| Algebra | 65 | 3,328 | 1,376 | 96 | 4,800 | 11,152 |
| Combined | 4 | 0 | 0 | 96 | 96 | 8,200 |

Peak counts virtual words at instruction cuts before spill recovery, including call preparation. Encoded text uses PE `.text` virtual size and Mach-O `__text` size. An independent walk of the fold instructions alone found 9,537 bytes fixed and 6,616 combined. The nine spilling instances contributed 208 stores and 208 reads. The three unspilled controls remain in the denominator for preservation and text. The unchanged x86 call and return protocol contributes another 3,296 implicit bytes for one traversal of each Windows fold, including entry and return. Counting those as well takes the total from 8,096 to 3,392 bytes.

| Producer count | Fixed spill bytes, both targets | Ready spill bytes | Ready peak | Combined peak |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 0 | 0 | 4 | 4 |
| 20 | 128 | 128 | 21 | 4 |
| 24 | 224 | 224 | 25 | 4 |
| 32 | 480 | 0 | 4 | 4 |
| 48 | 992 | 480 | 27 | 4 |
| 64 | 1,504 | 1,504 | 65 | 4 |

The 32-call source already consumes returns in producer order. The 48-call source uses odd positions then even positions. It can start early but must retain the even returns. The 64-call source needs its final producer to start. Independent source controls using earlier placements for 32 and 48 reproduced 0 and 480 bytes respectively. Sequential controls for 20, 24, 48 and 64 reproduced zero. Regrouping alone saved no spill bytes and increased total text by 16 bytes.

### Beyond XOR

| Six additional eligible folds | Spill bytes | Nonvolatile and link bytes | Explicit bytes | Image text bytes |
| --- | ---: | ---: | ---: | ---: |
| Fixed | 1,440 | 816 | 2,256 | 6,310 |
| Ready | 624 | 480 | 1,104 | 5,546 |
| Algebra | 1,440 | 816 | 2,256 | 6,310 |
| Combined | 0 | 48 | 48 | 4,870 |

These are a mask union, a [wrapping](../../spec/language/numeric_values.md) sum (`+%`) and a wrapping product (`*%`) of 32 words each on both targets. Together with XOR, the combined schedule attained the minimum explicit stack cost in **18 of 18** pairs, uniquely in 12. It eliminated 4,768 spill bytes and 2,144 nonvolatile preservation bytes. The remaining 144 explicit bytes are nine ARM64 link saves and restores. The implicit x86 cost is constant at 4,880 bytes. Zero is a lower bound on spill traffic. This establishes zero avoidable spill bytes on the eligible family, and a minimum combined cost among the four measured candidates only.

The qualification boundary matters. Three policy-domain expressions compile to ordinary helper calls in this configuration. A fourth case is direct wrapping subtraction. A fifth shares an input. All ten control images retained their original hashes and 2,400 total spill bytes. We have no lower bound proving these spills necessary under a larger model. Huffman coding, string hashing and dual-number floating-point arithmetic added six application images with 291 assignments. They also retained their original hashes. No application outside the generated pressure family demonstrated a win.

### Independent checks

* The initial problem dumps matched the preceding qualification on all 30 original images. Of the 908 final assignment inputs including homes, 896 remained identical and 12 changed. Every treatment passed 908 of 908 restricted minima on replay. Each had 498 zero-cost witnesses, 364 bound matches, 32 reductions and 14 searches. Assignment cost counts saved register units and broken affinities given the supplied graph and spill choices. It cannot decide whether different live ranges would cost less. Total original-corpus text fell from 82,076 to 79,140 bytes. The largest peak across that broader corpus fell from 65 to 13.
* A separate symbolic walk of 112 native listings, including the controls, replayed register and stack operations with a symbolic seed. It checked all 3,648 producer calls and 3,544 reduction operations against the sources. In the 72 eligible listings, the combined treatment issued 556 of 574 binary operations before the last producer. Ready issued 292. Both other treatments issued none. Ten injected corruptions failed and one valid commutation passed. This check assumes faithful disassembly and the observed calling conventions.
* We ran 220 native images and 64 target-specific Psi executions. All 208 non-timing images agreed with the corresponding Psi run on expected exit and program output streams. The string hash source produces a separate unused-domain compiler warning, checked explicitly. The 12 timing images checked their own expected checksums. They were excluded from Psi comparison. The study makes no six-target claim.

## Cost of the transformation

Both hosts ran checksum loops with 2,000,003 seeds. We timed two sets of eight rounds, alternating order after a warm-up and reversing the initial treatment order in the second set. A Windows observation averages two process lifetimes on a Ryzen 9 7950X. A macOS observation averages a timed batch of five launches on an Apple M4. Figures are median milliseconds per process. The change column is the median of the sixteen paired percentage changes from fixed to combined.

| Host and calls | Fixed | Ready | Combined | Paired change | Faster rounds |
| --- | ---: | ---: | ---: | ---: | ---: |
| Windows 32 | 118.77 | 113.11 | 114.79 | −2.82% | 9/16 |
| Windows 64 | 197.23 | 198.02 | 185.72 | −3.14% | 11/16 |
| macOS 32 | 78 | 74 | 74 | −3.95% | 12/16 |
| macOS 64 | 166 | 161 | 149 | −8.64% | 12/16 |

There is substantial timing noise. Ready and combined produce identical 32-call binaries, yet their medians differ. Windows 32 ranged from 15% faster to 67% slower. The samples include startup and concurrent host work. They support a traffic result more strongly than a speed prediction.

To measure compilation we disabled full capture, rebuilt the five larger pressure programs on both targets in forward and reverse treatment order and checked all 80 image hashes against the measured variants. Totals below are milliseconds over 20 builds per row.

| Treatment | Whole builds | Inside allocation |
| --- | ---: | ---: |
| Fixed | 27,628 | 264.806 |
| Ready | 28,478 | 233.632 |
| Algebra | 28,196 | 254.761 |
| Combined | 27,812 | 150.332 |

The combined builds took 0.67% longer in aggregate, while measured allocation time fell 43.23%. The whole-build delta includes process launch, earlier passes, scheduling, checking and emission. Its small magnitude relative to variation and the two rounds preclude a reliable estimate of isolated scheduler overhead.

## Replication and limits

The [test-only implementation](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/pressure_order.rs) and its independent checker run with the following commands.

```sh
timeout 900 mbx clippy -p selected-instructions-to-selected-instructions --all-targets -- -D warnings < /dev/null
timeout 900 mbx test --release -p selected-instructions-to-selected-instructions --lib < /dev/null
```

The measurement build used base `bbaed9f498b08e69e941821429ef1b619ddde38a` and experimental revision `bace1d92a0da63083326dc946d6b4c1f85f0a661`. The [measurement adapter](https://github.com/CathedralOS/Omega/commit/8d625075379de09b2a1fb77ca53455d961db7f12) is also available in the rebased history of [the study](https://github.com/CathedralOS/Omega/pull/15146). The evidence package contains the equivalent patch, inputs, captures, timing records and disassemblies. It is possible to reproduce the pressure sources with calls to `mix(37, salt)` through a parameterized fold, using salts one through the producer count. Mix XORs its arguments and multiplies by 131 modulo 2⁶⁴. Reduce the returns in increasing order for 12 and 32, alternating extremes for 20 and 64, decreasing order for 24, and odds then evens for 48.

In an isolated measurement checkout with that adapter and the archived `sources` placed at `target/ordering/inputs`, one combined capture and certificate replay use the following commands. Use an empty output and log directory for each run. Unset `OMEGA_ORDER_RESEARCH` for fixed, or use `ready` or `algebra`. Repeat for `macos_arm64` and each manifest input. These variables belong exclusively to the experimental build.

```sh
timeout 3400 mbx build --release -p omega -p selected-instructions-to-selected-instructions -p selected-instructions-to-bound-framed-machine --features selected-instructions-to-selected-instructions/pressure-order-research,selected-instructions-to-bound-framed-machine/allocation-research < /dev/null
mkdir -p target/ordering/example/log
OMEGA_ALLOCATION_DIR="$PWD/target/ordering/example/log" OMEGA_ORDER_RESEARCH=combined \
  timeout 145 target/release/omega build --target windows_x86_64 --build-dir target/ordering/example/native target/ordering/inputs/pressure32/build.omg < /dev/null
timeout 120 target/release/omega run --target windows_x86_64 target/ordering/inputs/pressure32/build.omg < /dev/null
OMEGA_REPLAY_DIR="$PWD/target/ordering/example/log" \
  timeout 1650 mbx test --release -p selected-instructions-to-bound-framed-machine --features allocation-research --lib replay_allocation_capture -- --nocapture < /dev/null
```

The conclusion is limited to the admitted fold family, the measured allocation policy and two ABIs. The optimization opportunity is upstream of the allocator. Before considering a named Build rule, we need evidence of similar shapes in applications, a way to price actual preservation and spill effects before committing, and independent validation through the normal rule catalog.
