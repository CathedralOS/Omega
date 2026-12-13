# Chordality before and after register equalities

Twenty functions in this experiment acquired a chordless cycle when allocation required a pair of noninterfering values to share a register. We replayed each mandatory equality, checked the first cycle against the incoming graph and certified the minimum cost of every admitted assignment problem. The optimization policy and emitted instruction stream are unchanged. The new machinery belongs to the optional `allocation-research` feature and its tests.

**Keep the original graph and the equality links available for analysis. Check chordality where a solver needs it.** Making chordality a mandatory condition of allocation admission would reject valid problems. A solver can exploit a verified elimination order on one relation while handling the remaining constraints explicitly.

The [production follow-up](allocation_production.md) checks the same minima and witnesses after changing the allocator, then measures the effect on emitted code.

## What changed in the graphs

The [first study](allocation_research.md) reported width on the graph of register domains after mandatory equalities. We rebuilt all 12 program and target combinations from the same revision, `685b80e24dd3`, with additional tracing. All 12 image hashes matched. We added the binary-heap Dijkstra sample, stack VM, finite-horizon controller and two programs with 24 and 48 live call results. Windows x86-64 ran locally and macOS ARM64 ran on a LAN Mac. Each target contributes a separate instance, including library code.

| Admitted instances | Original | Added | Combined |
| --- | ---: | ---: | ---: |
| Incoming interference graph chordal | 306 / 306 | 346 / 346 | 652 / 652 |
| Functions with transfers | 32 | 38 | 70 |
| Transfer merges | 166 | 154 | 320 |
| First losses of chordality | 10 | 10 | 20 |
| Later restorations | 0 | 0 | 0 |
| Chordal after merging | 296 | 336 | 632 |
| Exact minima established | 306 | 346 | 652 |
| Production at minimum | 297 | 337 | 634 |

The 20 losses come from eight packed-tape instances, two watershed instances, four Dijkstra instances and six controller instances. Six shortest cycles have length four, two length five, ten length six and two length eight. All came from transfers. There were no operand ties in this admitted corpus. Separately, 19 pressure attempts included one more loss in a packed-tape retry. We exclude retries from the function totals.

Each replay starts with the nonempty virtual ranges and raw interference edges. It follows [the producer's order](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/assignment/same_home.rs), ties before transfers, preserving the left representative. Each step rebuilds adjacency from the original edges and current representatives. The replayer intersects the members' candidate lists and checks the projected interference, directional early writes and repeated copy rows against the recorded domain problem. Keeping an equality as a separate constraint has exactly the same feasible assignments as identifying its endpoints, provided every member's legal list and every relation survives projection. Optional preferences only affect cost. Substituting a preference for a mandatory equality could admit a wrong transfer.

### A minimal counterexample from watershed

On Windows, machine 76 at step 11 receives virtual argument 216 and parameter 12 on Psi edge 59. The parameter already belongs to component 186. Immediately before this link the induced subgraph is the path

```text
216 -- 215 -- 214 -- 137 -- 186
```

Identifying 216 and 186 produces the cycle `216, 215, 214, 137` with neither diagonal present. The Mac version gives `226, 225, 224, 141, 196`. The [minimal path fixtures](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/tests/fixtures/allocation_research/positive/structure/losses.csv) preserve the representative IDs, transfer site and cycle for every loss, including the retry.

For a chordal graph and two distinct nonadjacent vertices, identifying them destroys chordality **if and only if** an induced path of at least four edges joins them. Such a path closes into a chordless cycle. Conversely, a new chordless cycle must contain the merged vertex. Its two cycle neighbors must attach exclusively to opposite endpoints, since a common endpoint would already give the same cycle before the merge. Neither endpoint touches the internal vertices of the remaining path, since such an edge would be a chord. Splitting the merged vertex therefore recovers an induced path. This argument concerns vertex identification. An interference edge between the two values would instead make a required shared home infeasible.

The [independent graph check](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/home_assignment/compute/research/solver/replay/structure.rs) peels simplicial vertices, each of whose remaining neighbors form a clique. Such a vertex cannot occur on a chordless cycle of length at least four. If peeling stops, try each remaining pivot and every pair of its nonadjacent neighbors. Find a shortest path between the pair avoiding the pivot and all its other neighbors. The shortest resulting cycle is induced and minimum in length because every possible hole supplies one of those paths. The checker verifies every cycle edge and nonedge or validates a complete perfect elimination order. On a first loss it also verifies all edges and nonedges in the lifted path. Final labels must agree with the independent maximum cardinality search in the assignment oracle.

In a separate replay we applied each of the 320 transfers alone to its original graph. Seventy created a hole. Each of the 20 affected functions had at least two such transfers. Omitting just the first offending transfer still left every one of those final graphs nonchordal. These are diagnostic graph experiments only. Execution requires all mandatory transfers.

### Keeping relations separate

The following counts treat an interaction as an undirected edge for structural analysis. The solver retains the actual direction, multiplicity and meaning of each relation. Unit activation costs can connect further variables and are excluded here.

| Graph used for the measurement | Chordal out of 652 |
| --- | ---: |
| Original interference | 652 |
| Original plus copy preferences | 652 |
| Original plus mandatory equality edges | 632 |
| Original plus equalities, preferences and early writes | 622 |
| Interference after equality identification | 632 |
| After identification plus preferences | 626 |
| After identification plus preferences and early writes | 626 |

The same 20 instances failed with equality edges alone as with merged domains. Delaying identification exposes a useful graph for analysis. It does not remove the interactions. The [uniform-register SSA coloring result](https://www.cs.ucla.edu/~palsberg/course/cs232/papers/HackGoos-ipl06.pdf) has stronger assumptions than this cost problem. [Copy coalescing by graph recoloring](https://doi.org/10.1145/1379022.1375610) studies the separate role of copy choices. The observed chordality of the incoming graphs remains empirical. No inference about all Omega programs, or a causal role for ownership proofs, follows from this sample.

## What the certificates prove

The [cost model](allocation_math.md#contract-and-cost) still minimizes the number of distinct marked written units, then the number of broken preference rows. A validated production assignment gives an upper bound. The [certificate solver](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/home_assignment/compute/research/solver/certificate.rs) independently checks membership, interference and directional overwrites and then uses the following lower bounds.

1. Both counts are nonnegative. A valid zero pair is already minimal.
2. Propagate singleton lists through hard relations. Every completion pays for all marked units common to every choice in at least one list. Count their union once.
3. In a clique, possible choices without additional marked units form a bipartite graph between members and views. A maximum matching bounds how many members can avoid a new charge. Multiply the matching deficit by the smallest positive remaining unit charge. Members of an interference clique cannot share written units. An early-write relation joins the clique calculation only after every permitted pair of choices is checked to be distinct with disjoint marked units. Take the strongest clique bound, since summing cliques could charge a unit twice.
4. Charge preferences with one fixed endpoint as unary costs and disjoint lists as unavoidable breaks. Relax the remaining preferences to a spanning forest. For each possible parent view the child can match it or pay one and take its cheapest assignment. A bottom-up pass gives the exact minimum on that forest. A top-down pass sends back the complementary costs, excluding the child's own contribution. The excess for a particular choice bounds the cost of fixing that choice. Omitting nonnegative rows in the relaxation is safe. The full scorer checks every original row.
5. Remove only choices whose conditional lower bound cannot strictly improve the current legal incumbent. Equivalent views must preserve every affected list, interference test, early-write direction and union cost under transposition. If all marked views are interchangeable with disjoint marks of equal size, an assignment within the incumbent budget can rename its used marked views into a prefix. Otherwise retain the full palette. Branch deterministically on surviving choices and rescore complete assignments.

The trial limit stays at 8,192. Trials now count candidate branches after reductions, so they are not directly comparable with the first enumeration. After checking the zero bound, the reference implementation limits the structured search to 512 domains, 1,024 view table entries and 32,768 candidate entries. Above 128 active views it skips the symmetry optimization. A cutoff leaves the optimum blank. Pressure failures have no production assignment and retain the separate feasibility search.

| Route | Original | Added | Combined |
| --- | ---: | ---: | ---: |
| Zero pair | 171 | 185 | 356 |
| Direct bound | 111 | 143 | 254 |
| Reductions without branching | 13 | 5 | 18 |
| Bounded branching | 11 | 13 | 24 |

At most 176 candidate branches were needed in the original corpus and 272 in the expanded corpus. The first study's 242 completed minima all agree. Among the 64 previously open instances, ARM64 Prism machine 8 immediately attains zero. The other 63 comprise 24 chordal instances with neither early writes nor transfers, 31 other chordal instances and eight nonchordal instances. Their respective counts above minimum were zero, five and four. All 25 isolated instances including Prism were certified without branching.

The [18 cost counterexamples](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/tests/fixtures/allocation_research/positive/structure/gaps.csv) contain the full domain inputs, production assignments, minimum scores and legal alternatives. Twelve improve the second coordinate by 16 preference rows combined at equal marked cost. The six 24-, 32- and 48-call stress instances improve marked cost by 66 units combined. These are opportunities in the model. Neither actual register saves nor encoded moves can be inferred from those numbers. The legal lists in these captures have no distinct active view IDs with overlapping physical footprints. Alias behavior is exercised separately by reduced tests. Shared mistakes in the upstream legality input remain possible.

## Qualification and reproduction

The same-revision captures had 4,654 copy instructions, 3,167 with identical assigned views, 268 inserted copy IDs and 943 modified preserved units. Six functions accounted for 166 stores, 362 reloads and 4,224 spill bytes. Peak pressure before recovery rose to 49 and maximum width to 48. Code sections totaled 59,218 bytes and files totaled 478,432 bytes. All 22 native and Psi pairs matched expected output, errors and termination. The original 12 builds retained 1,664 identical-home copies, 1,280 spill bytes, 29,484 code bytes and 255,744 image bytes.

The sum of three-run per-build stage medians was 102.023 ms for the original 12 inputs and 210.232 ms for all 22. The earlier original run measured 97.815 ms on the same shared host. These runs omitted reference search and capture. The difference does not isolate a compiler overhead. All added code is behind the optional research feature or its tests. The measurements used a capture build of the original compiler and ran the new oracle offline, so capture and replay time must be reported separately.

Follow [the capture procedure](allocation_research.md#capture) with closed stdin and bounded timeouts. Use a fresh directory for each compiler invocation. Keep the baseline switch unset. Add `samples/programs/algorithms/dijkstra_binary_heap`, `samples/programs/interpreters/stack_vm` and `samples/programs/scientific/finite_horizon_controller`, using selector 0 for the controller. For the two generated cases extend the original pressure program to 24 and 48 calls. Reduce 24 in reverse order and 48 in odd then even index order. The expected XORs for seed 37 are 1,056 and 11,648.

The additional files `graphs.csv` and `problems.csv` preserve the raw graph and the frozen projection. Dot-separated link triples give the two virtual IDs and the instruction or Psi edge ID. Use `OMEGA_REPLAY_DIR` to point to one capture or a parent with one capture per immediate child, optionally inside `log/`. The replay refuses ambiguous machine and attempt identities. It writes `merges.csv`, `factors.csv` and `certificates.csv` into each capture directory. Step zero is the incoming graph. Each subsequent step records the result after exactly one link, so the preceding row is its input. Successful home rows use attempt zero. The elapsed nanoseconds in certificates cover reference certification alone.

```text
mbx test -p selected-instructions-to-bound-framed-machine --features allocation-research --lib
mbx test -p selected-instructions-to-bound-framed-machine --features allocation-research --lib replay_allocation_capture -- --nocapture
mbx test -p selected-instructions-to-bound-framed-machine --lib
mbx clippy -p selected-instructions-to-bound-framed-machine --all-targets --features allocation-research -- -D warnings
```
