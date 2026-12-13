# Spill recovery in masked pattern search

The [predicate lifetime experiment](predicate_lifetimes.md) found 32 and 352 bytes of selected spill traffic for two schedules of the same Windows x64 program. The first consequential choice is **which lifetime to change**. Cut 9 repeatedly picks locally cheap temporaries that leave the exhausted set of preserved registers intact. Changing the two failed predicates immediately ties cut 2 at **32 bytes of emitted memory traffic**. Recomputing two frame addresses instead reaches **zero** on both schedules. It costs more code than the predicate pair.

These are static counts. Selected bytes count spill stores and loads in the admitted selected program. Emitted bytes count the memory operands that survive machine optimization. Neither measures dynamic path frequencies, cache misses or execution time. The research features leave the ordinary policy unchanged.

## The first divergence

[Masked pattern search](../../../samples/programs/collections/masked_pattern_search/main.omg) evaluates ten calls and tests the resulting predicates. A cut computes a conjunction after the indicated number of calls and uses it in the final test. All calls stay in source order. The two schedules already differ in their edge transfers and live ranges before recovery.

| Machine 1 | Cut 2 | Cut 9 |
|---|---:|---:|
| Initial peak live words / edge transfers | 13 / 2 | 14 / 9 |
| Virtuals before / after fixed occurrences | 264 / 314 | 278 / 328 |
| First failed register / pending failure after fixed occurrences | 169 / 192 | 146 / 169 |
| First two victims | 169, 192 | 192, 186 |
| Failed assignments / successful attempt | 2 / 23 | 18 / 39 |
| Spill rewrites / rematerializations / splits | 2 / 0 / 0 | 26 / 2 / 0 |
| Final virtuals / slots | 318 / 2 | 375 / 6 |
| Selected stores / loads | 2 / 2 | 17 / 27 |
| Emitted stores / loads | 2 / 2 | 17 / 15 |
| Selected / emitted spill bytes | 32 / 32 | 352 / 256 |
| PE text bytes / disassembled instructions | 2,817 / 609 | 3,121 / 651 |

In the recorded runs, attempts 1–10 assign other functions. Attempt 11 fails on 169 or 146 respectively. Materializing fixed occurrences inserts 50 copies in each case. The other functions succeed again, then attempt 22 fails on the same first register. Attempt numbers are capture-local. Join by machine and failure order if other functions run in a different order.

Both runs first restrict split and preemptive rematerialization to failed domains. Neither finds an admissible local split, before-use split, cold-call split, batch rematerialization or preemptive rematerialization. The [spill selector](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/assignment/runtime_spill/recovery/selection.rs) can choose a broader set of overlapping victims. Direct relief, nonzero span relief, next use and loop density tie for the decisive candidates. It ranks fewer occurrences beyond two ahead of membership in the failed domain.

* On cut 2 the failed predicates have no excess occurrence. The membership tie-break picks each failed predicate. Both changes take effect in one batch.
* On cut 9 each failed predicate has one excess occurrence. Virtual 192 has none, spans 36 live points and wins before 146 with 166 points. In the second decision 186 has none and spans 18 points. Both overlap the failed values. Neither belongs to the deficient clique. Removing the occurrence term alone chooses 146 and 169 and reproduces the same binary as prioritizing them explicitly.

The initial cut 9 ranking has 24 direct, nonzero-relief candidates with zero extra occurrences ahead of 146. All 24 eventually get rewritten. Two more, 322 and 318, initially span just two points and have zero relief. They grow to four points at attempts 26 and 32 respectively and also get chosen. The original ten-way conflict persists through attempt 32. Changing 169 leaves a nine-way conflict until 146 changes at attempt 38. Assignment succeeds at 39. This explains why counting the first set of cheaper candidates underestimates the cascade.

## Decision ledger

Each row gives the failed register, chosen virtual and resulting transfers in decision order. For example, `S396@192` is store instruction 396 to slot 192. A slot name can serve multiple victims. A suffix `e` means a later rewrite erased the transfer before the selected count, `m` means the final instruction is a register move and `x` means the final span is empty. An unmarked transfer reaches memory. Consecutive rows at one attempt precede the next assignment probe. The two byte columns attribute final costs back to each choice.

| Cut | Attempt | Failed | Victim | Transfers | Selected B | Emitted B |
|---:|---:|---:|---:|---|---:|---:|
| 2 | 22 | 169 | 169 | S373@169 R375@169 | 16 | 16 |
| 2 | 22 | 192 | 192 | S374@192 R376@192 | 16 | 16 |
| 9 | 22 | 146 | 192 | S396@192 R397@192 | 16 | 16 |
| 9 | 22 | 169 | 186 | S394@186 R395@186 | 16 | 16 |
| 9 | 23 | 146 | 163 | S398@192 R399@192 | 16 | 16 |
| 9 | 23 | 169 | 182 | S400@186 R401@186x | 16 | 8 |
| 9 | 24 | 146 | 154 | S402@192 R403@192x | 16 | 8 |
| 9 | 24 | 169 | 183 | S404@183 R405@183x | 16 | 8 |
| 9 | 25 | 146 | 184 | S406@192e R408@192m | 8 | 0 |
| 9 | 25 | 169 | 185 | S407@185 R409@185 | 16 | 16 |
| 9 | 26 | 146 | 320 | R410@186 | 8 | 8 |
| 9 | 26 | 169 | 181 | S411@192 | 8 | 8 |
| 9 | 27 | 146 | 159 | S412@186 R413@186x | 16 | 8 |
| 9 | 27 | 169 | 321 | R414@183 | 8 | 8 |
| 9 | 28 | 146 | 158 | S415@183 R416@183x | 16 | 8 |
| 9 | 28 | 169 | 322 | R417@192m | 8 | 0 |
| 9 | 29 | 146 | 160 | R418@192x | 8 | 0 |
| 9 | 29 | 169 | 173 | rematerialize | 0 | 0 |
| 9 | 30 | 146 | 161 | R420@183m | 8 | 0 |
| 9 | 30 | 169 | 177 | S421@192 R422@192 | 16 | 16 |
| 9 | 31 | 146 | 162 | S423@185 R424@185 | 16 | 16 |
| 9 | 31 | 169 | 178 | S425@186 R426@186 | 16 | 16 |
| 9 | 32 | 146 | 316 | R427@186 | 8 | 8 |
| 9 | 32 | 169 | 169 | S428@169 R429@169 R430@169m | 24 | 16 |
| 9 | 33 | 146 | 317 | R431@192 | 8 | 8 |
| 9 | 34 | 146 | 147 | S432@192 R433@192 | 16 | 16 |
| 9 | 35 | 146 | 150 | S434@186 R435@186 | 16 | 16 |
| 9 | 36 | 146 | 318 | R436@183m | 8 | 0 |
| 9 | 37 | 146 | 155 | rematerialize | 0 | 0 |
| 9 | 38 | 146 | 146 | S438@146 R439@146 R440@146m | 24 | 16 |

The two immediate rematerializations are 173 and 155. The fixed-occurrence temporaries 316–318 and 320–322 are among the later victims. Rewriting 181 removes copy 247 and the earlier store 406 from block 8. That leaves 44 of the 45 derived transfers. The emitter turns six reloads into register moves and removes six. The 24 spill rewrites outside the original clique account for 304 selected and 224 emitted bytes. The two predicates contribute 48 selected and 32 emitted bytes. All measured programs retain 27 static calls.

## Controlled alternatives

The first four cut 9 rows vary just the first two priorities and resume ordinary ranking afterward. The compiler admits every rewrite and rechecks assignment. Failure counts include the original obstruction and the post-materialization failure.

| Cut 9 priorities or experiment | Failures | Spills | Splits | Remats | Selected B | Emitted B | Text B |
|---|---:|---:|---:|---:|---:|---:|---:|
| 192, 186 (ordinary) | 18 | 26 | 0 | 2 | 352 | 256 | 3,121 |
| 146, 186 | 15 | 14 | 0 | 1 | 200 | 152 | 3,009 |
| 192, 169 | 28 | 26 | 0 | 2 | 352 | 256 | 3,121 |
| 146, 169 | 2 | 2 | 0 | 0 | 48 | 32 | 2,897 |
| 1, 146 | 2 | 1 | 0 | 1 | 24 | 16 | 2,913 |
| 1, 2 | 2 | 0 | 0 | 2 | 0 | 0 | 2,961 |
| Wider split and rematerialization search | 17 | 13 | 2 | 4 | 184 | 144 | 3,041 |

Choosing 146 first saves 152 selected bytes. Choosing 169 second alone saves zero. Together they save 304. Waiting one batch before choosing the predicates costs 80 selected bytes, and waiting one batch before rematerializing 1 and 2 costs 32. One frame address alone leaves 176 selected bytes in either trial. Reversing the winning pair still reaches zero.

The wider search skips the first, failed-domain-only pass. It splits fixed definitions 168 and 191, then rematerializes 155, 173, 176 and 1. None of the original clique members has an eligible fixed definition. This experiment mixes splits and rematerializations, so the difference cannot be attributed solely to splitting. A general splitter that cuts arbitrary live ranges at calls lies outside this model.

Virtuals 1 and 2 are cheap frame addresses with five and nine occurrences. The local pass omits both from preemption because they lie outside the failed domains. The wider pass also has an eight-occurrence threshold for cheap frame addresses. The ordinary fallback checks whether each chosen victim can be rematerialized before spilling it. Giving those addresses priority uses that existing admission path. Their repeated address calculations add 64 text bytes against the smaller predicate-pair binary, while saving 160 text bytes against ordinary cut 9. On cut 2 they remove 32 emitted bytes but grow text from 2,817 to 2,881 bytes.

## Exact comparisons and a compact predictor

For the original graph and again after fixed copies, reconstruct same-home components and intersect their candidate views. The following sets have all 45 pairwise interference edges and just the eight disjoint views 5, 20, 24, 28, 52, 56, 60, 64.

| Cut | Deficient clique (domain IDs) |
|---|---|
| 2 | 0, 1, 2, 70, 90, 110, 128, 146, 169, 192 |
| 9 | 1, 2, 30, 50, 70, 90, 110, 128, 146, 169 |

A coordinated reassignment of unchanged whole ranges cannot fit ten into eight. Even one deletion leaves nine. I independently tried every unordered pair from each clique on each of the four graphs. At each step choose the unassigned domain with the fewest remaining legal views, break ties by higher degree then lower ID, and try views in candidate order. Check every resulting color against its own list and both ordinary and early conflicts. All 180 cases have complete legal witnesses within 5,000 search nodes per case. Thus **two whole-domain deletions are necessary and sufficient**. Coloring says nothing about the cost of the instructions introduced to realize them.

I then compiled the 45 pairs per cut in ascending ID order, keeping the ordinary ranking after the two choices. Each pair resolved the pressure on the next assignment attempt. All 90 native programs returned successfully with empty output. The two Psi executions had the same outcome. Each choice passed through the compiler's normal rewrite rules. Only one pair per cut had zero spills. Zero is an exact lower bound for spill traffic, with no implication of optimal code size or speed.

The compact representation for these trials consists of the deficient clique, its capacity and three fields per candidate. Keep the rematerialization class, occurrence count and number of incoming definitions. For an admitted cheap frame address predict zero. For each remaining candidate in these pairs, charge eight bytes times the occurrence count plus eight per incoming edge definition beyond the first. Use the original virtual ID to find its edge definitions. In particular cut 2 domain 0 has two incoming edges and requires two stores and one reload. A domain ID can change during recovery.

| Pair composition | Trials | Selected B per trial | Final memory B per trial |
|---|---:|---:|---:|
| Cut 2, two addresses | 1 | 0 | 0 |
| Cut 2, address and predicate | 14 | 16 | 16 |
| Cut 2, address and join | 2 | 24 | 24 |
| Cut 2, two predicates | 21 | 32 | 32 |
| Cut 2, join and predicate | 7 | 40 | 40 |
| Cut 9, two addresses | 1 | 0 | 0 |
| Cut 9, address and predicate | 16 | 24 | 16 |
| Cut 9, two predicates | 28 | 48 | 32 |

Occurrences and class explain 81 of 90 selected totals. Accounting for incoming definitions explains all 90. These are within-family checks of a model developed on the counterexample. The unmodified sample provides another check. Its eleven-way clique has a deficit of three. Choosing frame addresses 0 and 1 plus predicate 145 or 191 predicts and realizes 16 selected bytes, down from 48. The other ten archived schedules needed no recovery. All thirteen original executable hashes reproduced.

For these x64 images the spill slots occupy the high end of the first frame beginning at `rsp+0x2f0`. The pair table uses the disassembled 64-bit accesses there. I cross-checked the slot boundary on ten detailed builds by matching selected IDs against the framed bytes, the bytes after forwarding and the bytes after local layout. Branch patching can shift final offsets. I matched surviving transfer spans to PE bytes in instruction order, requiring forward and backward matches to agree, and checked the decoded operands. Forwarding removes one memory read per spilled cut 9 predicate in these pair trials. That observation depends on the final physical register contents.

**The initial clique alone cannot predict unrestricted recovery.** The same cut 9 graph leads to 0, 24, 48, 200 or 352 selected bytes depending on which alternatives are retained. Even a pair that hits the clique once can leave 200 or 352 bytes. After off-clique choices, relief changes, slot reuse, copy deletion and the next failed domain matter. A practical bounded experiment would retain the normal choice, the failed-member pair and the cheapest eligible rematerialization pair. Validate each completed rewrite and retain the code size and traffic tradeoff. No additional search runs in ordinary compilation.

A second independent oracle considered a different question. For a frozen request stream, allow one optional resident word, independent operand scratch and mandatory writeback at calls and block boundaries. Enumerate intervals between accesses to the same slot. A retained read saves a reload and overwriting a retained dirty word saves its old store. Choose disjoint intervals by maximum total savings. This reproduces the existing [window model](allocation_traffic.md) at 32 and 264 bytes on the original cuts, 48 on the predicate alternative and 136 on wider cut 9. The emitter has several physical registers and can forward across blocks, so its 256 bytes on ordinary cut 9 do not contradict the one-word minimum.

## Reproduction and limits

Use the sample linked above. For cut 2 insert `let checks_through_2: bool = first && overlapping;` immediately after the second call and replace that prefix in the final conjunction with `checks_through_2`. For cut 9 do the same through `empty_pattern`, naming the local `checks_through_9`. Retain every call, the final `past_end` check, both byte guards and both outcomes.

Build the research compiler and exercise both feature configurations. Run each command with a timeout and closed standard input.

```text
mbx build -p omega -p selected-instructions-to-bound-framed-machine -p selected-form-encoding-to-resolved-layout --features allocation-research,recovery-trace
mbx clippy -p selected-instructions-to-bound-framed-machine -p selected-form-encoding-to-resolved-layout --features allocation-research,recovery-trace --all-targets -- -D warnings
mbx test -p selected-instructions-to-bound-framed-machine -p selected-form-encoding-to-resolved-layout --features allocation-research,recovery-trace --lib
mbx test -p selected-instructions-to-bound-framed-machine -p selected-form-encoding-to-resolved-layout --lib
target/debug/omega run --target windows_x86_64 --outputs <fresh-observations> <case>/build.omg
target/debug/omega build --every-validator --target windows_x86_64 --build-dir <fresh-build> <case>/build.omg
<fresh-build>/omega-program.exe
dumpbin /NOLOGO /DISASM:NOBYTES <fresh-build>/omega-program.exe
```

Use a fresh directory in `OMEGA_ALLOCATION_DIR` and set `OMEGA_RECOVERY_TRACE=1` for the native build. Capture stderr. The allocation feature prints the attempt, failure, roster scores, alternatives, choice, slot derivations and probes. The separate encoding feature prints instruction spans. With all validators enabled, the second span sequence is the check on unframed input. Use the first sequence for the emitted function.

Leave the following controls unset for the reference run. Use one at a time.

* `OMEGA_RECOVERY_PRIORITY=146,169` prioritizes the two failed cut 9 predicates. Use `1,2` for the frame pair. The list applies to every roster and retries, so use isolated cases. At most eight virtual IDs are accepted. An invalid list is ignored. The earliest listed active candidate visited by the selector wins. With no eligible match the ordinary choice stands.
* `OMEGA_RESEARCH_IGNORE_RELOADS=1` tests the existing occurrence-cost ablation.
* `OMEGA_RECOVERY_WIDE=1` starts with the existing wider pass. Like the priority list, this requires the allocation research feature and recovery tracing.

The experiments cover this program family and target. Code-generation overhead, dynamic execution costs, wider applications, other targets and general live-range splitting remain unqualified. The production policy stays unchanged.
