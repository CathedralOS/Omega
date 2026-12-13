# Which spills can instruction ordering avoid?

The [register assignment study](allocation_production.md) found a legal minimum for each admitted assignment. By then allocation had already inserted 292 stores and 630 reloads. We traced all 922 eight-byte accesses to nine generated functions. Keeping a repeated input in registers, using known call effects during recovery and avoiding speculative evictions cut spill traffic from 7,376 to 3,328 bytes. We also tested whether different instruction orders could reduce it further.

## Where the traffic comes from

Each stress function calls the same mixing function with a seed and a different salt, then reduces the results with XOR. Counts below are static, once per function per target. No representative application in this corpus emitted a measured spill. Nine of the twelve stress images did.

| Word | Stores | Reads | Bytes | What can replace it? |
| --- | ---: | ---: | ---: | --- |
| Incoming seed | 9 | 347 | 2,848 | Keep it in a register that survives the calls. No local defining expression can reproduce an arbitrary argument. |
| Single-use call results | 283 | 283 | 4,528 | Retain a different subset, consume results earlier where legal, or prove that a call may be repeated. The model forbids repeating calls. |

The emitted instructions account for all 922 accesses. The 136 x86-64 reads folded into memory-source XORs still read memory. One ARM64 load pair supplied two words. Overall, 921 instructions containing spill accesses occupied 5,100 code bytes. Some of those instructions also perform necessary computation. None of the stored words went unread and none of the reads had a surviving duplicate in a register at that point. A deletion-only cleanup cannot remove one with the other instructions and register operands frozen.

The existing [one-word carry model](allocation_traffic.md) closes its windows at calls. That explains why a spill can be expensive and still meet the local minimum. The same seed is needed on the other side of the boundary.

## A lower bound before inserting spill instructions

Freeze the initial failed graph, including call order, operand order, hard pairs and legal views. Allow whole, long-lived domains to leave register assignment at the cost of one store plus a reload per demand. Give each inserted transfer separate scratch and charge no moves. Leave the shorter domains in place. Do not split a live range, change instruction order, duplicate a call or specialize an input. Count each 64-bit transfer as eight bytes.

In every spilling function with *N* calls, the seed and the first *N* − 1 results form a clique. Each member conflicts with a singleton on view zero. The remaining common palette has *C* = 12 views on Windows x86-64 and 22 on macOS ARM64. At least *N* − *C* clique members must leave. Each costs at least 16 bytes, and the seed alone would cost 8*N* bytes. Retaining the seed and choosing *N* − *C* results to spill meets the bound. An independent check assigned every remaining domain and verified every interference and early-write edge in the nine frozen problems. The sum is 208 pairs or **3,328 bytes**.

This is a lower bound on the projected problem. A real rewriter has to allocate the scratch too. Saving a newly used nonvolatile register can add a prologue store and an epilogue load. We measure those separately. Also, no specific original spill is compulsory. Each victim can be protected in some optimal deletion set, verified separately for all 292 victims. Those alternatives cannot all be combined.

At the originally observed capacities of eight and six surviving results, protecting the seed alone gives 4,672 bytes in the projection. A different model can reuse the seed home for the penultimate result after copying the last argument. That handoff could remove one more pair in each function, or 144 bytes overall. This requires a split and appropriate temporary registers. The 3,328-byte proof does not cover that model.

## What changed in the compiler

* Recovery used to retry a single function without the facts about which physical register units its callees could overwrite. Now all workers read the same immutable table of already allocated callees. Each retry refines the rewritten ranges against that table. Unknown effects retain the conservative call rules. No worker publishes tentative assignments to another worker.
* Victim selection already distinguishes direct pressure relief, next-use distance and loop-weighted uses per live point. In straight-line code the loop counts often tie at zero. Break ties by the number of occurrences beyond two before considering membership and degree. A definition and one use incur no penalty. This estimates reuse and does not predict an exact number of loads.
* After a large batch, recovery could evict two or three additional values in anticipation of address temporaries. That extra step ignored the previous victim ranking. When the entire batch consists of direct frame stores and loads, try allocation first. A real remaining conflict still enters the normal retry path. Indirect and mixed batches retain the existing reserve.

The changes leave instruction order, call semantics, the post-allocation cleanup and the allocation verifier intact.

## What the allocator removed

The revised allocator reached 3,328 bytes in the same nine functions with all instructions in the original order. Every function met its own projected lower bound after allocating the actual spill instructions. That leaves **zero avoidable bytes under this fixed-order, whole-domain model** in the measured corpus. The model says nothing about changing the instruction order or introducing splits.

| Calls and target | Earlier bytes | Projected minimum | Revised bytes | Move ready XORs | Reduce in call order |
| --- | ---: | ---: | ---: | ---: | ---: |
| 20 Windows x86-64 | 336 | 128 | 128 | 128 | 0 |
| 24 Windows x86-64 | 432 | 192 | 192 | 192 | 0 |
| 24 macOS ARM64 | 464 | 32 | 32 | 32 | 0 |
| 32 Windows x86-64 | 624 | 320 | 320 | 0 | 0 |
| 32 macOS ARM64 | 656 | 160 | 160 | 0 | 0 |
| 48 Windows x86-64 | 1008 | 576 | 576 | 400 | 0 |
| 48 macOS ARM64 | 1040 | 416 | 416 | 80 | 0 |
| 64 Windows x86-64 | 1392 | 832 | 832 | 832 | 0 |
| 64 macOS ARM64 | 1424 | 672 | 672 | 672 | 0 |
| **Total** | **7,376** | **3,328** | **3,328** | **2,336** | **0** |

The last two columns use different source schedules on the revised compiler, described below. The 20-call Mac control remained spill-free. This experiment counted one traversal of each fold. It did not weight a generated case by an assumed application frequency.

We ran all eight switch combinations at 20, 24, 32, 48 and 64 calls on both targets. The code column here sums only these ten images' PE `.text` virtual sizes or Mach-O `__text` lengths.

| Enabled | Stores | Reloads | Spill bytes | Code bytes |
| --- | ---: | ---: | ---: | ---: |
| Earlier | 292 | 630 | 7,376 | 11,338 |
| Rank repeated uses | 292 | 586 | 7,024 | 11,302 |
| Keep callee summaries | 229 | 545 | 6,192 | 11,130 |
| Defer extra direct spills | 284 | 622 | 7,248 | 11,310 |
| Ranking and summaries | 229 | 523 | 6,016 | 11,086 |
| Ranking and deferral | 284 | 284 | 4,544 | 10,586 |
| Summaries and deferral | 208 | 524 | 5,856 | 11,078 |
| All three | 208 | 208 | 3,328 | 10,350 |

The changes interact. With the first two changes, seven seeds still spilled. Reinstating just the speculative reserve in the new 24-call regression test also evicted the seed. In the final binaries all 356 seed accesses and 75 result pairs disappeared, with no new victim. We matched each word by its producing call, or by the incoming argument for the seed. All 416 remaining accesses were ordinary result stores and reads. The 217 local carry windows had no gaps or unsupported cases.

### What survived encoding

The nine folds traded stack traffic for register moves. The number of instructions in the bodies rose from 1,983 to 2,005 despite the shorter encoding. Register-to-register moves increased from 64 to 504. The revised code still folded 121 x86-64 reads into XORs. The 416 instructions containing spills occupied 2,352 bytes. Neither this number nor the count of stack transfers is a runtime measurement.

| Static measurement | Earlier | Revised |
| --- | ---: | ---: |
| Spill traffic in nine folds | 7,376 B | 3,328 B |
| Register saves and restores in those folds, including link registers | 384 B | 1,216 B |
| Combined explicit stack traffic in those folds | 7,760 B | 4,544 B |
| Encoded bodies of those folds | 9,558 B | 8,583 B |
| Encoded text in all 30 images | 83,064 B | 82,076 B |
| Complete image sizes | 661,920 B | 660,384 B |

The net stack saving after preservation was **3,216 bytes (41.44%)**. All 21 previously spill-free images matched their same-build controls byte for byte. In the two 64-call functions the final number of domains fell from 558 to 488 on Windows and from 562 to 468 on macOS. Both now fit the unchanged 512-domain oracle limit. Replay certified 498 zero-cost solutions, 364 by a lower bound, 32 by reduction and 14 by search. The automatic solver established the restricted preservation and copy minimum for all 908 admitted assignments. The earlier run needed two separate certificates. These costs apply to the rewritten graphs, so two individually optimal assignments can still have different copy counts.

We separately checked all 50 final pressure assignments using a solver specialized to disjoint view footprints with interchangeable marked views. It checked candidate membership, interference and early writes before minimizing preserved units and broken preferences. This checks assignment given the spill choices. The clique argument and the measured transfers check spill volume independently.

## Moving the reduction

A separate source experiment kept all calls in order and left the formula for each result unchanged. In the first version we issued the original left-to-right XORs as soon as their operands existed. In the second we also grouped the XORs in call order. Bitwise XOR of these plain unsigned words is associative and commutative. Each bit is the parity of its input bits. Both versions consume each result once and leave the same call sequence. This argument does not permit moving arbitrary instructions across calls or changing an operation with ordered effects.

* The 32-call chain can consume each result immediately. On the phase-three compiler both targets went from a failed peak of 33 to an admitted peak of four, with no spills.
* The 48-call chain uses odd positions before even positions. Just before call 47, 23 even results, the accumulated odd results and the seed must survive. The projected minimum is 208 bytes on Windows and 48 on the Mac. The phase-three compiler actually spent 848 and 944 bytes after moving ready XORs. A lower bound alone does not fix a poor spill choice.
* The initial XOR in the 20-, 24- and 64-call expressions waits for the final result. Moving just the existing XORs cannot shorten that part of the live range. The projected total over all nine cases using early XORs is **2,112 bytes**.
* Reducing in call order across all five sizes removed every spill on both targets in the source experiment. The measured peak was four. Only two long-lived words cross a call in the abstract schedule. Short-lived arguments and results also need registers.

With all three allocator changes, moving the ready XORs costs 400 and 80 bytes in the 48-call case. The resulting total of 2,336 bytes exceeds the separate eager model by 224 bytes. The projection omits short-lived scratch, so we have not proved that all 224 bytes can be eliminated in the actual rewrite. Grouping in call order still costs zero spill bytes at every tested size.

These are deliberately different source schedules. The compiler has no new permission to move instructions across calls.

## Scheduling after allocation

A separate analysis held the emitted instruction multiset, physical registers and memory order fixed. It enumerated 5,768 dependency-legal orders across 903 eligible straight-line runs from all 30 phase-three images. The decoder admitted a restricted integer and stack subset. Control transfers, potential entries and unmodeled operations cut runs. The graph enforces read-after-write, write-after-read, write-after-write and memory order. A permutation cannot shorten the graph's critical path. It can fill otherwise idle issue slots.

The model counts 1,925 ordinary operations, 1,755 memory operations and six multiplies. Assume one cycle for arithmetic and stores, three for a multiply and four for a stack load. Limit each cycle to one memory operation and one multiply. Compare front-to-back single and dual issue with dual issue that can pick from four positions starting at the oldest waiting instruction. Each instruction consumes one issue slot. These resource limits approximate contention. They are not measured port assignments.

Of 72 runs with a faster modeled alternative and no regression across three issue models, 21 had such a choice that did not increase peak live general-purpose registers for any live-out set. Requiring each final register definition to be ready no later left four ARM64 reductions. Starting some loads earlier saved 13 single-issue cycles in aggregate, three with four-position lookahead, and none with eight-position lookahead. The number of memory accesses stayed fixed. These are static model results. They do not predict a measured speedup on a particular CPU.

For a fixed instruction suffix, the live set at its start consists of registers read before their first write plus the live-out registers untouched by that suffix. For each candidate cut, take as live-out just the bits that can increase the candidate's count there. Removing other bits cannot increase the reference peak. Adding each remaining bit increases the candidate's count by one and the reference peak by at most one. Testing this set for every cut therefore suffices to check peak domination for every live-out set. Explicit enumeration agreed on all 4,925,516 order and live-out combinations.

We repeated the analysis on all 30 revised images. Across 910 runs with 3,666 instructions and 2,263 dependency edges, the enumerator checked 6,723 legal orders. There were 31 runs with a modeled improvement, 19 that also passed the peak guard and two that also preserved final readiness. Only the 48- and 64-call ARM64 reductions remained. The aggregate improvement was 12 single-issue cycles, 12 in-order dual-issue cycles and one cycle with four-position lookahead. At eight and sixteen positions both improvements disappeared. We left the physical instruction scheduler unchanged.

## What the native programs cost

The short workload executes each fold once. To separate useful work from process startup we also checked and timed 2,000,003 folds per process. We discarded one warm-up pair and alternated order across eight measured pairs. Each observation is the mean lifetime of two processes on Windows or the elapsed time of a batch of five on macOS divided by five. This includes startup. The Mac clock rounds each batch to hundredths of a second. The hosts were shared. Ratios below use the median of within-pair ratios. They can differ from dividing the two median times.

The first comparison uses the previous compiler for both runs and changes the reduction order in source.

| Calls | Target | Original ms | Call order ms | Ratio | Range | Lower time |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 32 | Windows x86-64 | 137.27 | 134.09 | 0.972 | 0.876–1.288 | 7/8 |
| 32 | macOS ARM64 | 72.00 | 70.00 | 0.960 | 0.842–1.111 | 5/8 |
| 64 | Windows x86-64 | 267.64 | 240.13 | 0.953 | 0.685–1.324 | 6/8 |
| 64 | macOS ARM64 | 131.00 | 123.00 | 0.946 | 0.797–0.984 | 8/8 |

The second comparison holds source order fixed. Each pair compares the earlier settings to all three changes using the same compiler binary. We repeated the full comparison because of the variation on the Windows host.

| Calls | Target | Earlier ms | Revised ms | Ratio | Range | Lower time |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 32 | Windows x86-64 | 236.74 | 211.87 | 1.031 | 0.590–1.526 | 4/8 |
| 32 | macOS ARM64 | 69.00 | 72.00 | 1.000 | 1.000–1.086 | 0/8 |
| 64 | Windows x86-64 | 215.67 | 210.93 | 0.957 | 0.876–1.041 | 6/8 |
| 64 | macOS ARM64 | 117.00 | 118.00 | 0.991 | 0.898–1.138 | 4/8 |
| 32 | Windows x86-64 repeat | 161.36 | 179.18 | 1.127 | 0.756–1.554 | 3/8 |
| 32 | macOS ARM64 repeat | 54.00 | 53.00 | 0.981 | 0.906–1.038 | 4/8 |
| 64 | Windows x86-64 repeat | 234.75 | 215.71 | 0.942 | 0.892–1.176 | 6/8 |
| 64 | macOS ARM64 repeat | 105.00 | 104.00 | 0.991 | 0.963–1.038 | 4/8 |

The 64-call Windows case had a lower paired median in both trials. The 32-call Windows case had a higher paired median in both. These small, noisy trials do not establish a general runtime gain. The extra register moves and preservation work warrant measuring applications with actual spills before tuning further.

For compilation time we repeated the ten pressure builds in each order with `OMEGA_ALLOCATION_TIMING_ONLY=1`. All 40 images matched their capture hashes. Total allocation-stage time changed from 148.13 to 117.16 ms in one round and 182.73 to 160.47 ms in the other. These are two observations on stress cases. They do not estimate whole-build overhead.

## Reproduction

The original binaries and the source-order probes used the [phase-three compiler](allocation_production.md#reproduction). The paired recovery comparison uses the compiler from this change on base `2df5f14c57d65e26531dcbd02b25176fad7b501c`. Keep the other research switches unset. Use a new build directory and an empty absolute `OMEGA_ALLOCATION_DIR` for every capture. The research switches below are absent from normal builds.

Each switch restores one aspect of the earlier allocator. For the baseline set all three to 1. For normal operation leave them all unset. The pressure probes cover all eight combinations.

| Set to 1 in a research build | Effect |
| --- | --- |
| `OMEGA_RESEARCH_ISOLATED_RECOVERY` | Drop callee summaries during retries. |
| `OMEGA_RESEARCH_IGNORE_RELOADS` | Ignore extra occurrences during victim ranking. |
| `OMEGA_RESEARCH_RESERVE_DIRECT_SCRATCH` | Restore speculative headroom even for direct batches. |

Use the [30 program and target pairs](allocation_production.md#reproduction). In the pressure generator, keep every call in ascending salt order. To create a ready-order version, bind each next prefix XOR after both of its operands have been defined, using the original reduction order. For the call-order version, combine each new result into the accumulator immediately. The 32-call ready-order version already has that form. For longer timings, call the same fold on each seed from 0 through 2,000,002 and XOR the outputs, expecting 64 for 32 calls and 3,072 for 64. Every group of 128 consecutive seeds aligned to 128 contributes zero. XOR with a salt below 128 merely permutes this group and the number of salts is even.

For the negative control, set only `OMEGA_RESEARCH_RESERVE_DIRECT_SCRATCH=1` and run the research unit test filtered to `direct_spill_batch_does_not_evict_extra_call_survivors`. It must fail by evicting the seed. Clear the switch before running the suite.

Run the following commands with bounded timeouts and closed stdin except for declared program inputs. Set `OMEGA_REPLAY_DIR` to the capture parent for the explicit replay only. Compare the native program on its target with the expected status and streams and with `omega run --target <target> <build.omg>` on the short tests.

```text
mbx build --release -p omega -p selected-instructions-to-bound-framed-machine --features selected-instructions-to-bound-framed-machine/allocation-research
target/release/omega build --target <target> --build-dir <fresh> <build.omg>
mbx clippy -p selected-instructions-to-bound-framed-machine --all-targets --features allocation-research -- -D warnings
mbx build --release -p selected-instructions-to-bound-framed-machine
mbx test --release -p selected-instructions-to-bound-framed-machine --lib
mbx test --release -p selected-instructions-to-bound-framed-machine --features allocation-research --lib
mbx test --release -p selected-instructions-to-bound-framed-machine --features allocation-research --lib replay_allocation_capture -- --nocapture
```
