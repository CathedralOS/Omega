# Production register exchanges

The previous allocator left 18 functions above their [independently certified minima](allocation_structure.md). A single move could split an existing match or collide with another value. Recovery also chose some homes without information about completed callees. We now move groups of values together and revisit singly used saved registers after recovery. The change closed all 18 gaps, saved 136 code bytes and removed 42 decoded stack operations on the original workloads. The reference solver stays outside the default compiler.

## Preserve structure while solving

Preserve useful mathematical structure along with semantic facts and profitable alternatives. When a transformation hides that structure, keep a way to recover the original relations where another decision needs them. Require a proof or a check for each solver precondition. Never reject a legal program solely because its graph fails that check.

Original virtual identities, interference, operand ties, edge transfers and copy preferences remain in the live ranges. The allocator works on the required equality components, with candidate intersections and directed conflict rows. It keeps preferences separate and never makes a preference mandatory. The research build can replay individual equalities. Duplicating the entire original graph for production would add work without helping the exchanges below.

### What can be proved before merging

Assume a rooted tree of program points, with one node for each relevant boundary including edge uses. Each nonempty virtual value must occupy a connected subtree. Two virtual values must interfere exactly when their subtrees share a point. Then the incoming graph is chordal. Pick a subtree whose highest node has greatest depth. A neighboring subtree meets it at some point. Both highest nodes lie on the root path to that point, and the neighbor starts no deeper. The neighbor therefore contains the chosen highest node. All remaining neighbors form a clique. Repeating this choice gives a perfect elimination order.

One sufficient way to meet the connectedness assumption is a single definition dominating every use, with liveness through every intervening point on the dominance path to a live use and no extra disconnected fragments. This is the subtree argument of [Gavril](https://doi.org/10.1016/0095-8956(74)90094-X) applied to the usual [SSA coloring setting](https://www.cs.ucla.edu/~palsberg/course/cs232/papers/HackGoos-ipl06.pdf). It proves no optimality result for physical register lists, directed overwrites or copy costs.

Omega's [fragment construction](../../../source-rust/subsystems/compiler/psi-to-native/representations/selected-instructions/analyses/src/dataflow/live_ranges/compute/fragments.rs) can describe several disjoint spans per identity. The [overlap calculation](../../../source-rust/subsystems/compiler/psi-to-native/representations/selected-instructions/analyses/src/dataflow/live_ranges/compute/interference.rs) takes their union when producing pairs. Those storage rules alone are insufficient. In one block give A the two half-open spans [0,2) and [7,9), B [1,4), C [3,6) and D [5,8). The edges are AB, BC, CD, DA, with both diagonals absent. This is a counterexample at the fragment representation level. It does not demonstrate that checked Omega source reaches those spans. No universal pre-merge invariant is assumed.

For each merge starting in a chordal graph the research replay predicts a loss by looking for an induced path of at least four edges. Choose a neighbor exclusive to the first endpoint. Traverse vertices outside the two closed neighborhoods until reaching an exclusive neighbor of the other endpoint nonadjacent to the starting neighbor. A shortest connecting path under this restriction is induced. The [identification criterion](allocation_structure.md#a-minimal-counterexample-from-watershed) proves both directions. Compare the prediction with independent elimination and cycle verification after the merge. Once a graph already has a hole the criterion no longer applies. Keep checking the resulting graph directly.

## How production chooses a move

The first opportunity is a broken copy. Try exchanging the two views. A conflict with another occupant of the requested view forces a move to the vacated view. Previously matching copy partners can follow if their lists allow it. The algorithm checks every changed component against its neighbors using the same directional physical conflict rules as initial placement. A later change must check the edge again, so the last changed endpoint checks the final pair. Third aliases that cannot participate in this exchange stop the attempt. Each component moves at most once per exchange.

Charge the change in satisfied preferences at each move, both by count and by loop weight. For an edge with both ends moving the two intermediate terms cancel. A neutral exchange may enable one more exchange. Commit only a strict increase in count without losing weighted support. Abandon a failed or interrupted attempt by undoing its moves in reverse order. Every exchanged view was already in use, so the written unit union cannot grow. This use of register symmetry is local. It checks actual legality rather than assuming symmetric lists. [Hack and Goos](https://doi.org/10.1145/1379022.1375610) describe the broader recoloring approach.

A second opportunity is a preserved view held by just one component. This pass counts occupants for view IDs below 128. It cannot participate in a matched copy with a different component. Move it to a legal, conflict-free view with no preservation or avoidance charge. This can reduce the saved union without breaking a match. Aliases and target conventions can prevent a physical saving. Recovery runs one function in isolation. Before caching its result the batch driver can use existing clobber summaries from completed callees to expand the legal lists. It skips any recovered function whose own summary could already have influenced a caller. Only the singly occupied view pass runs at this point. No recovery instruction or spill choice is changed.

Each invocation has a limit of 1,024 domains and 8,192 charges for affinity visits, conflict checks and preservation candidates. The bounds limit exploration, with additional work for list membership, maintaining changes and building the tables. The limits do not guarantee optimality. Clique matching and forest dynamic programming were useful as independent certificates. They need extra matching and conditional cost tables. The measured opportunities did not require constructing those tables in production. The reference matching bound now prices only active list entries. Inactive narrow aliases had made the bound weaker in the compiler than in a sparse replay of the same problem.

## Paired results

We built the same 11 programs on Windows x86-64 and macOS ARM64 with exchanges off and on. Baseline programs, frozen domains, hard relations, preferences, costs and assignments matched phase two. All 634 previously optimal assignments were unchanged. All 18 previously improvable functions reached their original minima. The copy cases gained 16 matches. The six pressure functions used 66 fewer marked units. They still had the same spill store, reload and byte counts.

We added topological order, bounded sensor compression and 20- and 64-call stress programs with alternating low and high reduction indices. Peak pressure in failed attempts reached 65 live values and width 64. The first pass left one missed preference in the Windows sensor compressor. In machine 102 a later exchange made view 20 available to domain 29, which could then join domain 12. Rescanning reduced the cost from (8, 10) to (8, 9). That one change affected only the Windows sensor image. It changed neither its code-section length nor its count of decoded register moves. The extra workloads are development evidence, since we used the sensor result to refine the pass.

| Measurement | Original 22 builds, earlier → new | Added 8 builds, earlier → new |
| --- | ---: | ---: |
| Production at minimum, including the two direct proofs below | 634 → 652 of 652 | 239 → 256 of 256 |
| Solved by the automatic oracle | 652 → 652 | 254 → 254 |
| Copy rows with identical views | 3,167 → 3,183 of 4,654 | 1,394 → 1,416 of 1,872 |
| Modified preserved units | 943 → 877 | 334 → 296 |
| Inserted copy instruction IDs | 268 → 268 | 187 → 187 |
| Spill stores / reloads | 166 / 362 → 166 / 362 | 126 / 268 → 126 / 268 |
| Spill traffic in bytes | 4,224 → 4,224 | 3,152 → 3,152 |
| Observed allocation-stage frame traffic in bytes | 10,478 → 10,478 | 5,696 → 5,696 |
| Code-section bytes | 59,218 → 59,082 | 24,206 → 24,094 |
| Image bytes | 478,432 → 477,920 | 184,000 → 184,000 |
| Decoded register moves | 1,543 → 1,527 | 495 → 474 |
| Decoded stack reads / writes | 986 / 1,323 → 965 / 1,302 | 468 / 535 → 457 / 524 |
| Decoded stack access bytes | 18,518 → 18,038 | 8,592 → 8,368 |

The measured code saving was 136 bytes on the original set and 248 bytes across all 30 builds. Of the original saving, 32 bytes came from copy cases and 104 from pressure cases. In the latter, removing register saves also removed 21 reads and 21 writes. Each x86-64 pressure program saved four 8-byte operations in each direction. Each Mac pressure program saved three 16-byte paired operations in each direction. The allocation-stage frame measurement misses this effect. There was no demonstrated reduction in spill traffic.

The incoming graphs were chordal in all 908 admissions. Of 506 transfer steps, 32 caused a first loss, with 20 in the original set. The earlier elimination orders, cycle and induced path witnesses matched on every original step. Keep the 29 pressure attempts separate from the 908 admissions. A function instance counts once per program and target, including library functions shared by programs.

### Two larger cases have short certificates

The 64-call pressure problems have 558 Windows and 562 Mac domains. The automatic oracle stops at 512. Leave both statuses as unsupported. These two cases admit separate lower-bound checks directly against the frozen inputs.

On Windows the eight destination domains 109, 113, 117, 121, 125, 129, 133, 137 are pairwise constrained to distinct views. Each has just five unmarked options, 0, 36, 40, 44 and 48. Each source immediately preceding one of these destinations is fixed to 0, and the domain three positions after the destination is also fixed to 0 and conflicts with that destination. So every one of these eight copies must break and only four unmarked options remain. At least four marked views are necessary. Each costs four distinct units. The assignment reaches (16, 8).

On the Mac the six destination domains 113, 117, 121, 125, 129, 133 have the same fixed-source and fixed-blocker argument. Six breaks are unavoidable. The assignment reaches (0, 6). In these two problems each candidate reads units it writes, distinct active views have disjoint footprints and the directed overwrites used above forbid identical views. The argument does not extend to arbitrary aliases.

## Measurement boundaries

Measure PE `.text` virtual size or Mach-O `__text` size directly from each file. Disassemble each section using Apple LLVM 21 with `xcrun llvm-objdump --no-show-raw-insn -d`. Count x86-64 movb/w/l/q with two register operands and ARM64 mov with two numbered W or X registers. For static stack traffic count those x86-64 moves with a direct RSP-relative memory operand plus pushq/popq, and SP-relative ARM64 ldr/str, ldur/stur and ldp/stp with the operand widths. Count a pair once and include both widths. The disassembly includes padding and data and has 327 unknown entries in each setting across all builds, none in the pressure programs. These are counts of the specified decoded forms. They exclude implicit call traffic and unrecognized addressing forms. Neither these totals nor the oracle measure dynamic memory traffic.

For execution, compare each image on its own target with Psi on Windows using the matching target. Check termination, stdout and stderr independently against the expected result. All 60 checks passed. Dijkstra exits 154 and the stack VM exits 70 on success. Other cases exit zero. Byte-identical images reuse the result identified by SHA-256. Of 30 pairs, 21 had different images. For these, alternate execution order by round, discard one warmup round and retain six. Time seven process lifetimes per batch on Windows and 40 invocations per batch on the Mac using the remote clock. This includes process startup. On the original set the median of the per-program ratios of median batch times was 0.994 on Windows and 1.000 on the Mac. Individual ratios ranged from 0.811 to 1.079. A runtime speedup is unestablished.

### Compilation cost

The release compiler with research enabled ran three fresh timing-only builds per setting, program and target. The earlier setting ran first in rounds one and three, the new setting in round two. All 180 images matched the corresponding full capture by SHA-256. Summing each build's median allocation time gave 223.57 → 239.10 ms (+6.9%) on the original programs and 343.76 → 339.20 ms (−1.3%) on all programs. The median of individual after/before ratios was 1.062 and 1.036 respectively. On the original programs the three round totals in milliseconds were 269 → 234, 208 → 293 and 295 → 251. The sums of median wall times for the whole build commands were 51.906 → 52.457 s on the original workloads and 71.008 → 73.001 s overall. These include startup, I/O and scheduling delays. Concurrent work on this host makes the size and even sign of a small difference uncertain.

We also pinned the compiler process to logical CPU 10 after launch for two rounds, switching order in round two. All 120 builds reproduced the full-capture hashes. The machine remained shared. The sums of per-build means for the allocation stage were 306.99 → 341.80 ms (+11.3%) on the original set and 457.91 → 479.96 ms (+4.8%) overall. Across the original builds that is 1.58 ms extra per build. For whole build commands the corresponding sums were 95.20 → 97.79 s and 137.30 → 138.61 s. The median individual whole-build ratio was 0.999 for both groups.

These observations suggest a real allocation cost on the original workloads. The two unpinned and pinned comparisons put that cost at roughly 0.71 and 1.58 ms per original build, each below 0.05% of its measured build time. This fraction describes the measured stage difference only. It cannot explain all the variation in whole build time. We kept the bounded exchanges for the demonstrated code savings and avoided a general solver in production. A dedicated host and longer-running applications would be needed for a reliable latency or throughput claim.

## Independent review

Enumerating all 16,384 simple six-vertex graphs with a designated nonedge covers every possible choice of endpoints up to relabeling. Of 9,630 chordal inputs, 372 lost chordality. A separate enumeration tested vertex subsets for connected induced degree-two subgraphs and searched simple paths with no nonconsecutive edge. It found the same counts and no discrepancy. The committed test uses the neighborhood predictor and independent post-merge classification instead.

The [frozen test](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/home_assignment/compute/research/solver/replay/production.rs) runs production exchanges on the original 18 inputs with unit votes. Its input omits loop weights, so the full paired builds also run the production weighting. A second calculation checks every final home against the original legal list, all interference and directional overwrite pairs, and recomputes marked-unit unions and repeated copy rows. It enumerates the minimum marked palette before minimizing copy breaks under the measured list symmetries. The calculation checked list symmetry, disjointness of different active views and self-conflict for every input. It confirmed 652 original minima and 256 additional minima, including the two direct proofs. Six of the additional problems needed branching in this separate implementation. Shared upstream omissions in the legality model remain possible. The checks are independent implementations and tests, with no external peer review.

## Reproduction

The measurement compiler used `633277203c731f255f4f1faf73b29d0617e6fc6f` with the allocation changes in this study. The allocation sources were identical after rebasing onto `860968ae79a68e8564562a276cbf137a7019aa92`. The post-rebase checks covered the crate and replay. The paired image measurements use the earlier base.

Follow [the original capture procedure](allocation_research.md#capture) and [the expanded workload list](allocation_structure.md#qualification-and-reproduction). Add `samples/programs/algorithms/topological_order` and `samples/programs/scientific/bounded_sensor_compression`. Use the sensor's `data/abrupt.bin` input and expected stdout. In the pressure generator use 20 and 64 calls, reducing first, last, second, penultimate and so on. The expected XORs for seed 37 are 8 and 5,248.

Keep `OMEGA_RESEARCH_BASELINE` unset throughout. Use `OMEGA_RESEARCH_NO_EXCHANGES=1` for the earlier allocator and unset it for the new one. This switch is compiled out of ordinary builds. Use separate, fresh build and capture directories. For stage timings set `OMEGA_ALLOCATION_TIMING_ONLY=1`. Unset it for full captures. For the explicit replay test only, set `OMEGA_REPLAY_DIR` to the parent of the captures. The replay writes its results there. Run with closed stdin and bounded timeouts.

```text
mbx build --release -p omega -p selected-instructions-to-bound-framed-machine --features selected-instructions-to-bound-framed-machine/allocation-research
mbx build --release -p selected-instructions-to-bound-framed-machine
mbx clippy -p selected-instructions-to-bound-framed-machine --all-targets --features allocation-research -- -D warnings
mbx test --release -p selected-instructions-to-bound-framed-machine --features allocation-research --lib
mbx test --release -p selected-instructions-to-bound-framed-machine --features allocation-research --lib replay_allocation_capture -- --nocapture
mbx test --release -p selected-instructions-to-bound-framed-machine --lib
```
