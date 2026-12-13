# How long should Omega keep alternative spill recoveries?

**A bounded experiment on two x86-64 calling conventions**

13 December 2026 · Compiler research · Experimental only

## Abstract

A register allocator can rewrite dozens of lifetimes before it changes the set of values that cannot fit. We gave Omega three ways to recover from the same failed assignment and compared their completed allocations. A small interference graph identified a profitable first choice in a family of masked searches. On the difficult Windows schedule, two changes replaced 28. Selected spill traffic fell from 352 bytes to 48 by targeting failed predicates and to zero by recomputing addresses. Recomputing cost 64 more encoded bytes than changing the predicates.

Linux exposed the limit of this explanation. Its failed values straddled overlapping cliques. Every one of nine Linux predicate plans left a second obstruction. A compact witness predicts a promising route here, but neither the size of one clique nor the amount of selected traffic determines the fastest program. Comparing every route also raised median allocation time by 61% on an easy Windows case. The experiment leaves ordinary Build behavior unchanged.

## 1. Question and experimental unit

In [the original trace](recovery_trace.md), ten checks in [masked pattern search](https://github.com/CathedralOS/Omega/blob/b111a669e32775fcc71330ce3af868201c296b2b/samples/programs/collections/masked_pattern_search/main.omg) retain predicates across calls. **Cut 2** computes the conjunction of the first two after the second check. **Cut 9** combines the first nine after the ninth. Each final test uses the saved conjunction and the remaining predicates. Calls retain their order. The two programs enter allocation with different lifetimes. We compare recovery policies *within* each schedule. We never infer a recovery effect by subtracting one schedule from another.

A trial starts at the same failed function after fixed occurrences have been materialized. It ends with a recovered selected function and checked register homes or a failure. A separate compilation forces each route on the principal cases so that even a losing candidate reaches physical emission. The in-compiler comparison stops before final encoding. Its ordering is lexicographic in selected spill bytes and selected instruction count including terminators. Equality keeps the first candidate. No timing, host load or runtime profile enters this decision.

## 2. What can be certified?

Let each vertex denote one unsplit lifetime. Let its list contain the register views legal throughout its spans and early clobbers under the incoming call facts. For each interference edge the endpoints must have different views. For a pairwise adjacent set $C$, let $P$ be a palette containing every member's list.

**Lower bound.** At least $d = |C| - |P|$ members must change when $d > 0$. Otherwise more than $|P|$ unchanged members would require distinct elements of $P$. Aliases between distinct views can only reduce the usable capacity. This argument assumes fixed lists and interference. A rewrite can change both. The bound counts lifetime changes, with no implied price per store, load, split or computation.

**Several obstructions.** For a proposed set of changed vertices $S$, every certified clique must satisfy $|S \cap C| \ge d$ in the frozen deletion model. A violation disproves sufficiency. Satisfying the inequalities alone gives no general coloring guarantee. When a deletion set of size $d$ leaves a directly checkable list coloring of the whole graph, the lower and upper bounds meet for minimum cardinality in that model.

### Independent check

We used the exported graph from the failure immediately before local recovery. On the principal examples this is attempt 22, after 50 inserted copies. A separate checker read vertex IDs, candidate lists and ordinary edges. It verified distinct members, all pairwise edges and the union of legal views. For each distinct proposed deletion set, it tried list coloring by choosing the remaining vertex with the fewest available views, breaking ties by higher degree. We checked every returned color against its list and every surviving edge. A search timeout supplies no negative evidence. For the nine unresolved searches we found a second oversized clique and verified it directly on the same graph.

| Frozen graph result | Distinct plans | Evidence |
|---|---:|---|
| Minimum deletion count attained | 36 | 23 plans preferring addresses or their identical fallback, plus 13 distinct Windows predicate plans |
| Proposed deletion insufficient | 9 | A surviving clique larger than the palette on Linux |
| Unresolved | 0 | Among these 45 proposals only |

The check models the exported ordinary interference and allowed view IDs. It omits the remaining physical constraints, rewrite instructions, costs and changes of schedule. The real allocator checks the rewritten program independently. Its legality checks remain decisive.

### A second clique defeats the first recommendation

On Linux cut 9 the ten values `90 110 146 169 1 2 30 50 70 128` compete for six views. Deleting `90 110 146 169` hits the four-value bound. The seven vertices `1 2 3 4 30 50 70` still interfere pairwise and still have only six views. The actual recovery additionally rematerializes 4. Changing `1 2 90 110` instead leaves a colorable frozen graph. Execution of the recovery algorithm still changes 4 along the way. Even an exact frozen minimum need not describe the allocator's rewrite sequence.

Linux cut 2 gives a different warning. Values 110 and 4 both fail, yet there is no edge between them. Requiring the entire failure queue to form a clique missed the obstruction in our initial experiment. Starting from individual failed values found a ten-way conflict. In the uncut Linux case a residual eight-way clique survives the first five predicate deletions. Two more changes are necessary in that frozen residual graph.

## 3. Bounded implementation

The [research comparison](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/assignment/runtime_spill/recovery/frontier.rs) uses the existing multi-failure local pass. It recomputes refined caller legality from incoming facts and checks ordinary edges directly. The failure list suggests seeds. It never proves that the failed values form a clique.

1. Take the first failed value's legal palette and keep nonempty lists contained in it. Build one 64-bit adjacency mask per peer. Greedily extend the seeds in descending degree order with stable index ties. If the joint attempt fails, try each seed alone and prefer a larger witness, then more failed members.
2. **Ordinary** runs unchanged. **Obstruction** prioritizes eligible witness members, failures first, up to the deficit. **Rematerialize** prioritizes eligible cheap frame addresses in the witness and fills remaining places from the obstruction plan. Only candidates the live selector offers can be prioritized. Splitting, batching, further rematerialization and all safety checks still operate.
3. **Retain** runs ordinary first, skips identical speculative lists and keeps only the best completed result and the active trial. If ordinary fails or has unknown traffic, the existing result and retry path stand. Failed or unpriced alternatives cannot win. **Predict** tries the address plan when distinct and the obstruction plan otherwise. It retries ordinary on failure or unknown cost. This single-route heuristic gives up the comparison guarantee.
4. Each trial starts from the original state. Within a trial, rewritten interference is computed by normal recovery. The original witness only orders choices. It never validates a new assignment.

The screen declines unsupported tuples, entry transitions, empty or excessive palettes, oversized input and missing witnesses. Limits are 2,048 virtual registers, 32,768 input edges, 64 peers, eight initial failures and eight recorded transformations per speculative pass. The adjacency masks occupy at most 512 bytes. Domains, lookup tables, compiler facts and completed programs use additional memory. At most two extra local passes run. The bound applies to speculative transformations, not to ordinary recovery, the cost of one rewrite or the whole compiler. No cross-product of choices is retained across functions.

## 4. Results by calling convention

### Windows x64

| Schedule and route | Rewrites | Stores + loads | Selected B | Emitted spill B | Frame B | PE .text B |
|---|---:|---:|---:|---:|---:|---:|
| Cut 2 ordinary or obstruction | 2 | 2 + 2 | 32 | 32 | 1,112 | 2,817 |
| Cut 2 addresses | 2 | 0 + 0 | 0 | 0 | 1,080 | 2,881 |
| Cut 9 ordinary | 28 | 17 + 27 | 352 | 256 | 1,432 | 3,121 |
| Cut 9 obstruction | 2 | 2 + 4 | 48 | 32 | 1,128 | 2,897 |
| Cut 9 addresses | 2 | 0 + 0 | 0 | 0 | 1,080 | 2,961 |

Rewrites count admitted spills, splits and rematerializations on the winning path. They exclude work discarded during comparison. Stores and loads are selected operations. We matched the Windows binaries by SHA-256 to the disassembled examples in [the earlier investigation](recovery_trace.md). Only the emitted column accounts for later forwarding. The modified preserved-unit count in the main function remained 32, with eight saved general registers. Frame bytes are the allocation report's frame measure. The PE column is the whole image's code section.

On cut 9 the first choice changes from 192 to 146 or 1. Ordinary recovery makes 21 choices outside the obstruction before touching it. Its 26 spills and two rematerializations amount to 14 rewrites per unit of deficit. Its selected traffic is eleven times cut 2's, while emitted traffic is eight times as large. The two focused routes each need one rewrite per unit. The address plan trades 64 extra code bytes for 32 fewer emitted spill bytes relative to the predicate plan on both schedules.

### Linux x64

| Schedule and route | Rewrites | Stores + loads | Selected B | Frame B | RX extent B | Guest instructions | Reads + writes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Cut 2 ordinary or obstruction | 5 | 4 + 4 | 64 | 1,144 | 6,888 | 1,980 | 579 + 515 |
| Cut 2 addresses | 4 | 2 + 2 | 32 | 1,112 | 6,936 | 1,988 | 577 + 513 |
| Cut 9 ordinary | 52 | 30 + 46 | 608 | 1,688 | 7,368 | 2,033 | 600 + 541 |
| Cut 9 obstruction | 5 | 4 + 8 | 96 | 1,176 | 6,968 | 1,980 | 579 + 515 |
| Cut 9 addresses | 5 | 2 + 4 | 48 | 1,128 | 7,016 | 1,988 | 577 + 513 |

These ELF files have no section table. RX extent is the executable load segment's file size, including a fixed 4,096-byte prefix before the code, data and padding. Compare within target. The main function still modifies 24 preserved units and saves six general registers. Whole-program preserved-unit sums remained 48 on Linux and 60 on Windows across the principal routes. No principal case split a lifetime.

Cut 9 falls from 13 to 1.25 rewrites per unit of deficit. Its two focused routes differ by 48 selected bytes and 48 bytes of executable extent. Cachegrind 3.22.0 counted eight extra instructions and four fewer data references for the address route. These are whole-execution counts on the supplied input. They do not isolate spills. In particular the two Linux obstruction routes execute identical instruction and memory-reference counts despite different selected totals.

### A deliberately bad first choice

Eight additional Windows compilations started from the same cut 9 graph with 328 vertices and 2,539 ordinary edges. Only the order offered to the existing selector varied. The following table lists actual choices. The next graph is the first new graph for the same function, including a successful assignment if it finishes immediately.

| Choices | Next edges | Edges lost / gained | Final edges | Selected B |
|---|---:|---:|---:|---:|
| 1, 2 | 1,971 | 631 / 63 | 1,971 | 0 |
| 192, 1, 2 or 1, 192, 2 | 2,231 | 327 / 19 | 1,979 | 16 |
| 192, 186, 1, 2 | 2,563 | 8 / 32 | 1,987 | 32 |
| 146, 169 | 2,470 | 95 / 26 | 2,470 | 48 |
| 192, 146, 169 or 146, 192, 169 | 2,500 | 63 / 24 | 2,478 | 64 |
| 192, 186, 146, 169 | 2,563 | 8 / 32 | 2,486 | 80 |

Putting 192 after a sufficient pair leaves it unused. Putting it first costs 16 bytes. The prefix 192, 186 introduces more edges than it removes. The same next graph admits completions costing 32 and 80 bytes. Its edge count cannot price a continuation without knowing which alternatives remain. This is a concrete reason to retain the input state until a candidate finishes.

## 5. How much can the compact representation predict?

We evaluated 42 target and input combinations in retain mode. Four are the principal cases. Another 24 combine both targets with the uncut program, six enlarged uncut inputs, two enlarged early cuts and three enlarged late cuts. The remaining 14 are Windows controls. They comprise cuts 3 through 8, three incremental conjunctions, masked byte scan, record range search, verified sorted insert and two pressure tests.

| Group | Cases | Witnesses | Strictly lower selected traffic |
|---|---:|---:|---:|
| Principal schedules | 4 | 4 | 4 |
| Uncut and enlarged schedules | 24 | 18 | 18 |
| Controls | 14 | 1 | 0 |

The 23 witnessed cases required 68 completed trials. Their selected totals were 5,008 bytes under ordinary recovery, 1,744 under the obstruction plan and 912 under retention. These totals weight many related inputs equally. They describe the experiment, with no estimate of real workload frequency. The remaining 19 cases took the existing route. In particular, pressure 32 still produced 320 selected bytes. The Windows byte scan produced 80 bytes under both distinct plans. No improvement was demonstrated on those controls.

A rule that prioritizes cheap frame addresses inside the certified set picked a minimum **among the measured routes** in all 23 cases, including the byte scan tie where the two priority lists coincide. It would require 23 scored passes instead of 68. We checked the rule against the completed table on all 23 and ran it independently on the four principal inputs. Each single-route executable matched retention and forced address recovery byte for byte. This is a within-family result. The candidates and rule were designed after studying masked search.

The rule predicts the preferred route better than it predicts the price. Linux cuts 2 and 9 both have ten members, six views, a deficit of four and two prioritized frame addresses. Their address routes select 32 and 48 bytes respectively. Predicate multiplicity and interactions outside the first clique matter. Even the richer frozen coloring certificate misses new temporaries and actual cleanup. A useful next screen would measure coverage of several overlapping obstructions and distinguish incoming definitions from single-use values. It should be challenged on unrelated workloads before extending the compiler.

## 6. Execution, compilation and memory

### Repeated execution

We wrapped each Linux schedule in a checked loop calling the original search two million times. The six wrappers preserved the measured spill totals and passed both validators. Cachegrind counts above are from single searches. The following times are native elapsed milliseconds per two million calls on one pinned virtual CPU, including process launch. We discarded one warm-up per binary and rotated the order across twelve rounds. The Linux VM reported an AMD Ryzen 9 5950X processor.

| Schedule | Ordinary median (range) | Obstruction median (range) | Addresses median (range) |
|---|---:|---:|---:|
| Cut 2 | 400.8 (389.9–415.6) | 399.7 (388.9–411.9) | 361.7 (343.0–394.1) |
| Cut 9 | 433.6 (424.9–443.8) | 398.0 (393.5–402.2) | 393.4 (385.9–415.0) |

Cut 2 ordinary and obstruction have the same hash. Their difference illustrates timing noise. Addresses beat ordinary in 11 of 12 paired cut 2 rounds and all 12 cut 9 rounds. Against the smaller obstruction binary they won 9 of 12 cut 9 rounds with overlapping ranges. Both focused routes look promising against ordinary cut 9. These timings include layout, instruction scheduling and the entire loop. They cannot attribute a speed difference solely to memory traffic. We did not time Windows execution or estimate a universal price for a spill byte.

### Compiler cost

Each cell below is a median of six fresh build directories. Each target and schedule used a disjoint group of four virtual CPUs on the same Linux VM, with simultaneous groups and all six policy orders within each group. We disabled detailed graph logging and enabled timing only. All 72 executable hashes matched the corresponding detailed runs. The measured compiler was a development build with optimizations disabled for the principal packages. These are research overhead estimates. Release qualification requires a separate run.

| Target and schedule | Allocation ms, ordinary / retain / predict | Whole build s, same order | Peak RSS MiB, same order |
|---|---|---|---|
| Windows cut 2 | 37.31 / 60.20 / 36.17 | 2.34 / 2.28 / 2.30 | 404 / 414 / 402 |
| Windows cut 9 | 149.27 / 156.92 / 41.17 | 4.66 / 4.50 / 4.53 | 438 / 433 / 432 |
| Linux cut 2 | 32.97 / 50.95 / 31.49 | 2.43 / 2.54 / 2.40 | 411 / 411 / 410 |
| Linux cut 9 | 177.93 / 191.74 / 38.95 | 4.74 / 4.61 / 4.61 | 437 / 430 / 437 |

Retention raised median allocation time by 55–61% on cut 2 and 5–8% on cut 9. Prediction avoided most of the ordinary cascade on cut 9. Whole-build times vary enough that we make no general compiler speed claim. The largest median increase in process peak RSS was about 10 MiB. Process RSS includes the rest of compilation and cannot establish the allocator's incremental memory cost. The largest individual peak was about 455 MiB.

## 7. Reproduction and qualification

The [measured research revision](https://github.com/CathedralOS/Omega/tree/b111a669e32775fcc71330ce3af868201c296b2b) adds no ordinary Build option. Use the repository's pinned mbx and an isolated checkout. Run measurements under the LAN VM heavy-job guard. For the principal inputs, copy the masked search program and its Build file. Place a Boolean conjunction of the first two or nine results immediately after the corresponding call and replace that prefix in the final test with its name. For enlarged cases add one through six calls to `absent(find(input, @wildcard[..], offset))` with successive offsets from 9. Put them after `past_end` for uncut sizes one through four and immediately before it otherwise. Append their predicates after `past_end` in the final test. Early and late variants use one through two and one through three extra checks respectively. Incremental controls combine consecutive groups of two, three or four before the final partial group.

```sh
timeout 1200 mbx build --config profile.dev.opt-level=0 \
  --config profile.dev.package.proof-admission.opt-level=0 \
  --config profile.dev.package.terminal-semantics.opt-level=0 \
  --config profile.dev.package.selected-instruction-analyses.opt-level=0 \
  --config profile.dev.package.wire.opt-level=0 \
  -p omega -p selected-instructions-to-bound-framed-machine \
  -p selected-form-encoding-to-resolved-layout \
  --features allocation-research,recovery-trace </dev/null

mkdir -p "$capture"
OMEGA_ALLOCATION_DIR="$capture" OMEGA_RECOVERY_TRACE=1 \
OMEGA_RECOVERY_FRONTIER=retain timeout 200 target/debug/omega build \
  --every-validator --target linux_x86_64 --build-dir "$capture/build" \
  "$case/build.omg" </dev/null >"$capture/out" 2>"$capture/error"
timeout 100 target/debug/omega run "$case/main.omg" </dev/null
timeout 20 valgrind --tool=cachegrind --cache-sim=yes \
  --cachegrind-out-file="$capture/profile" "$capture/build/omega-program" </dev/null
```

Use a new directory for each run. Repeat the build for `windows_x86_64`. Leave the frontier variable unset for ordinary behavior or set it to `obstruction`, `rematerialize`, `retain` or `predict`. For the ordering counterexamples leave the frontier unset and set `OMEGA_RECOVERY_PRIORITY` to the comma-separated order with tracing enabled. For timings unset tracing, set `OMEGA_ALLOCATION_TIMING_ONLY=1`, omit validators and use GNU time with `%e,%U,%S,%M`. Use `stage.csv` for allocation time. Detailed runs write `obstructions.csv`, `alternatives.csv`, graph and attempt tables when applicable. Only `traffic.csv` and `recovery.csv` describe the admitted program. Speculative attempts also appear in diagnostics.

The 64 detailed builds include the 42 retention cases, four extra modes for each principal case and six Linux loop builds. All passed TargetOperationCorrespondence and FixedFrameCorrespondence. Eight forced orderings passed both as well. All 28 Linux and 36 Windows binaries ran on their target hosts. Windows sorted insertion returned its expected 58. The other 63 returned zero. All eight Windows order perturbations returned zero. Psi independently returned without output for both cuts, the original sample, three enlarged cases and masked byte scan.

**Decision.** Keep the alternatives behind the research feature. The [explicit Build policy](../../spec/build/optimizations.md#exact-selection) is unchanged. The most useful time to defer this decision in the tested family is until a complete home assignment exposes the survival of other obstructions. Even that point precedes forwarding and layout. Before promotion, test unrelated applications, code size and hot paths on their real targets, qualify release compilation and allocator memory, and retain deterministic fallback when evidence is weak. The current study establishes neither a globally optimal recovery algorithm nor a general speed advantage.
