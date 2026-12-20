# Which extraction costs can we certify cheaply?

A shared producer costs bytes once even when several outputs use it. The [production selector](../dp_extract/dp_extract.rs) compares its existing proposals with the [bounded solver](../dp_extract/bounded.rs). The independent [cover](cover.rs), [width](../bytes/byte_replay/width.rs) and [enumeration](../bytes/byte_oracle.rs) checks run only in tests.

## Production extraction

The solver ranks existing legal instruction alternatives by the sum of their encoded prices. It never schedules a pass or adds an instruction form. The stage still owns [exact optimization selection](../../../../../../../../../../wiki/spec/build/optimizations.md#exact-selection). A complete schedule wins first on bytes, then latency plus spill penalty, latency, and reciprocal throughput. A complete tie keeps the earlier proposal. A byte optimum need not minimize these secondary metrics. Copies, placement, and subsequent allocation can change the answer for the program.

The solver visits at most 128 classes including aliases and scans at most 1,024 tiles in the reachable classes. For each domain of size `d`, reserve `d²` work units for dominance tests. Each elimination table has one row for each combination of surviving neighbor states, including absence where permitted. For `r` rows, `s` local states and `m` incoming messages, reserve `r × s × (1 + m)` units before constructing that table. The initial solve and both retry branches share the same 4,096 rows and 65,536 work units. These limits bound the extra minimization work. The existing tree solve, sharing proposals and schedule comparisons still run independently. No limit depends on host speed, memory or thread count.

Insufficient budget, unsupported topology or an inconsistent reconstruction keeps the existing sharing heuristic. An unknown tile price retains the original latency objective for the whole solve. No legal cover rejects the proposal. Standard builds expose diagnostics without enabling a pass. To count each extraction once, group `DAG certified` events by architecture and code, `DAG fallback` by architecture and reason, and `DAG rejected` and unpriced `DAG fixed` calls separately. Keep diagnostics out of timing runs.

```bash
timeout 1500 mbx build --release -p omega < /dev/null
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
OMEGA_DAG_EXTRACTION_AUDIT=1 timeout 90 target/release/omega build --timings-tsv --target windows_x86_64 --build-dir build/extraction-audit samples/programs/gui/dungeon_crawler_smoke/build.omg < /dev/null 2>audit.log
timeout 480 mbx test -p selected-instructions-to-selected-instructions --lib aegraph::noltis -- --nocapture --test-threads=1 < /dev/null
```

| Certificate code | Decision |
|---|---|
| 0 | Fixed plan or independent choices after removing mandatory operands and dominated alternatives |
| 1 | Original tree DP with no charged sharing, or a forest of one-neighbor messages |
| 2 | A cycle required two-neighbor messages |
| 3 | One binary materialization decision followed by two bounded solves |

On a width refusal, choose one optional producer with one real encoding and no optional inputs. Every plan either omits it or pays its price once. In the first branch forbid every tile needing it. In the second allow every such use and charge the producer once. Remove the vertex in both branches. The lesser feasible minimum is exact because these cases exhaust the possibilities and all remaining constraints are unchanged. There is no recursive retry. An unsupported branch, missing price or exceeded size limit keeps the heuristic. The dense four-by-four regression exercises this boundary.

### Historical opt-in qualification on Windows x86-64

At base `88d949e621f2` with the opt-in candidate in [#14727](https://github.com/CathedralOS/Omega/pull/14727), the generated three-by-three family gave the following results. The test enumerates 46,080,576 assignments independently. It prints every baseline miss with both masks and the literal vector when `OMEGA_COVER_MISSES` is set.

| Family | Baseline misses | Excess bytes | Codes 0 / 1 / 2 / 3 | Candidate misses |
|---|---:|---:|---|---:|
| Arm64 | 4,690 | 22,368 | 5,505 / 10,731 / 714 / 10 | 0 |
| x86-64, small literals | 1,044 | 1,800 | 5,505 / 10,731 / 714 / 10 | 0 |
| x86-64, mixed literals | 675 | 1,352 | 2,793 / 13,443 / 714 / 10 | 0 |

For that historical paired build experiment, use the command recorded in #14727 with distinct output directories under `build` and the manifests under `samples/programs` in `gui/dungeon_crawler_smoke`, `scientific/disk_collision_lab`, `interpreters/stack_vm` and `arithmetic/dot_product`. Discard one warm-up pair per program. Alternate the order of modes 0 and 1 over eight more rounds. Measure process start to exit, peak working set and the Native 06 row of the timing TSV. Native 06 includes the extractor and surrounding optimizations. Use the median percentage change within the 32 pairs. The ranges below resample whole rounds with replacement 5,000 times and take the middle 95%.

| Metric | Median paired change | Approximate range |
|---|---:|---:|
| Whole build | +0.23% | −2.64% to +2.90% |
| Native 06 | +5.20% | +0.72% to +13.65% |
| Peak working set | −0.01% | −0.58% to +1.06% |

The host was shared. Summing all times instead gives +4.55% for whole builds and +6.28% for Native 06. The sample cannot establish the 1% and 10% ceilings. These measurements predate production integration and exclude the complete schedule comparison.

Every paired output matched by SHA-256. The four images together occupied 60,416 bytes on Windows x86-64 and 58,128 bytes on Linux Arm64 in a separate cross-build. On Windows, compare `omega run --target windows_x86_64 <manifest>` with the two images, using one digit 0 followed by LF for the disk lab and closed input otherwise. All 168 native launches agreed on stdout, stderr and exits (0, 0, 70, 32). The median paired process time changed by +1.52% over 20 alternating rounds after warm-up. Identical images make this a measure of launch and host variation. Arm64 execution remains unmeasured.

## When extraction ties cannot recover the cheapest placement

The [Prism fixtures](../../../tests/fixtures/byte_oracle/positive/prism/repaired.trace) expose two different ways to overpay. In two regions the first repair creates a scaled index, freeing a raw input before the first clobber. The other consumer can then reuse that index and discard its private constant. Both final covers cost 39 bytes before placement. The better order plus four output copies costs 51 bytes. Stopping after the first repair had cost 53. Three more regions fell from 377 to 371 bytes and two from 335 to 323 when their complete schedules fit. The checked fixture uses explicit proof origins and current signed-immediate prices. The last two input sequences now cost 394 bytes each and their placements still cost 323.

The [placer](../placement.rs) revisits consumers once after a successful replacement. It reprices the current cover including newly reachable and discarded producers. A replacement must admit a complete order and strictly reduce bytes including copies. Both passes share the same 256 search visits. A 128-bit predecessor mask bounds live slots including temporarily added producers. Schedules beyond that limit keep the existing fallback. This heuristic cannot guarantee a global optimum when reaching it requires two individually unprofitable moves.

To test whether ties alone suffice, [replay](../bytes/byte_replay/byte_replay.rs) first minimizes raw tile bytes. The [placement oracle](../bytes/byte_placement.rs) independently minimizes encoded tiles, mandatory destinations, saves and deferred copies. If the witness uses more raw bytes, repeat the placement search restricted to **every** cover at the raw minimum. Both searches may retain the original. Only a strict gap after this second search rules out every tie. An exhausted budget proves nothing. A checked witness concerns the captured alternatives and virtual homes before register allocation.

On the original [Omega capture](#capture-and-replay), 1,196 of 1,227,627 x86-64 visits and 391 of 615,755 Arm64 visits required higher raw prices, saving 1,510 and 1,604 modeled bytes respectively. Another 3,192 Arm64 visits had a higher-priced witness with an equally good raw-minimum placement. For example, one x86-64 graph can use a four-byte immediate add of 69 to a known zero. With two threatened inputs the best legal result costs ten bytes. Materializing 69 for five bytes leaves just one three-byte copy. The existing placer already recovered that saving.

The [regression rows](../../../tests/fixtures/byte_oracle/positive/placement_tradeoffs/cases.txt) record architecture, original price, extraction minimum, restricted placement minimum, unrestricted placement minimum, input cutoffs and graph. Repeated visits sharing these fields need one regression. For new captures, set `OMEGA_DAG_JOINT=1` on the replay command below and compare `restricted=Ok(...)` against `placed`. Exclude ties and report errors separately.

```bash
timeout 480 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib -- aegraph::placement aegraph::byte_placement aegraph::byte_replay aegraph::noltis::cover --test-threads=1 < /dev/null
OMEGA_DAG_JOINT=1 OMEGA_DAG_COVERAGE=1 OMEGA_DAG_TRACES="$trace" timeout 360 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib compare_production_traces -- --nocapture < /dev/null
```

## When a cover is exact

Start with the demanded classes of an acyclic, fully priced extraction graph. A child required by every legal alternative of a required class is also required. Repeat to closure. A zero-cost input with no dependencies is always available. Each other optional producer must depend only on required classes or free inputs. This makes its cheapest standalone price independent of all other decisions.

For each required class, collect the optional producers used by any alternative.

- With none, charge the cheapest alternative.
- With one, charge the cheapest price without that producer as the baseline. Add the price difference when available to the producer's weight.
- With two, require that no alternative works without either producer, and that each one alone suffices. Add an edge between them. Reject any other case, including a third optional operand, nested optional work or a non-bipartite conflict graph.

For a sum of a shift and a literal, an immediate add needs the shift. A shifted add needs the literal. A register add needs both. Let `p10`, `p01` and `p11` be the cheapest legal instruction prices when the left, right or both producers are available. The last price includes single-producer alternatives. On the three allowed states, the price equals

```text
(p10 + p01 - p11) + (p11 - p01) * left + (p11 - p10) * right
```

Substitution gives the three prices directly. Add the constant once per demand and accumulate the two signed adjustments on top of the standalone producer prices. Retain a negative weight in the constant part and select that producer for free in the remaining problem. On x86-64, a seven-byte immediate competing with four-byte forms reduces the literal's weight by three bytes per use. Two already-required shifts can still justify a five-byte literal because 5 + 4 + 4 is less than 7 + 7.

**From a plan to a cover.** Its optional materializations meet every edge. Charging each once and taking the cheapest available instruction at each required class can only decrease the plan's cost. The minimum adjusted cover plus the baseline is therefore a lower bound.

**From a cover to a plan.** Materialize the chosen producers and select each required class's cheapest available instruction. The acyclic dependencies admit a producer-first order. Starting from the roots drops unused work. The resulting plan costs at most the adjusted cover plus baseline. Both bounds agree at the minimum. The test independently walks the reconstructed plan and requires equality.

For equal Arm64 prices, exchange a leaf edge into a maximum matching by replacing any edge at its neighbor. Remove both endpoints and repeat. The reference augments along alternating paths and recovers the cover from unreached left vertices and reached right vertices. A disjoint matching of equal cardinality proves minimality ([Kőnig's theorem](https://math.mit.edu/~goemans/18433S07/matching-notes.pdf)). The test uses one augmenting path at a time. A connected 5×5 control needs four vertices drawn from both sides.

For arbitrary prices, the [weighted cut construction](https://hochbaum.ieor.berkeley.edu/files/ieor266-2014.pdf#page=100) gives source-to-left and right-to-sink arcs their nonnegative vertex prices. Each left-to-right edge has capacity greater than the sum of those prices. A minimum cut must pay for one endpoint of every edge. The reference checks the flow on these edges as a lower bound by verifying that each vertex's total load fits its price and the packed total equals the cover cost. Dense flow storage is limited to graphs of at most 256 classes in trace replay.

**Placement remains separate.** [Encoder pricing](../bytes/byte_cost/byte_cost.rs) binds low registers separately for each instruction. [The four-input regression](../bytes/byte_replay/byte_replay.rs) needs 12 bytes for cutoffs (0, 1, 2, 3) but 15 for (0, 1, 2, 2) because a save becomes mandatory. A graph-only certificate cannot distinguish them. It says nothing about missing patterns, downstream spills or final image size.

## Expanded paired run

At Omega revision `892572d6c814`, the [paired harness](noltis.rs) gave the production extractor, NOLTIS in both tie orders and the certificate solvers the same target-legal tiles. Each shift now has a distinct input and distance (1, 2 or 3). Demand one of 265 subsets of nine sums using all six operands. The six-bit XOR mask independently requires the three shifts and then the three literals. That makes 16,960 cases per row. Each row also checks all 15,360,192 assignments of one of three instructions to every demanded sum. The separate enumerator charges shared operands once. It never calls either optimization algorithm.

| Target and literals | Both optimal | Omega alone optimal | Insertion-order NOLTIS alone optimal | Both miss | Exact bytes | Omega bytes | NOLTIS bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Arm64 (5, 11, 17) | 7,724 | 4,546 | 4,546 | 144 | 838,368 | 860,736 | 860,736 |
| x86-64 (5, 11, 17) | 7,313 | 8,603 | 0 | 1,044 | 1,052,494 | 1,054,294 | 1,103,504 |
| x86-64 (5, 511, 515) | 1,500 | 14,785 | 147 | 528 | 1,080,491 | 1,081,843 | 1,206,944 |

Every joint miss also survived reversing NOLTIS ties. For example, Arm64 mask 78 demands sums (0, 1), (0, 2), (1, 0) and (2, 0) by shift and literal index. XOR mask 54 already requires shifts 1 and 2 and literals 1 and 2. Those four producers cover every sum. Four producers, four adds and four XORs cost 48 bytes. Each heuristic pays 52.

The cut matched enumeration on all three rows. Matching also matched every Arm64 case. Required operands covered all sums in 5,505 cases. Leaf reduction finished another 11,019. Only 436 had a nonempty core. These are counts of generated graphs before placement. They do not estimate how often a compiler benefits from matching.

```sh
timeout 330 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::noltis::cover::expanded_corpus -- --nocapture < /dev/null
```

Set `OMEGA_COVER_MISSES=1` to print each production miss with target, literal triple, sum mask, XOR mask and bytes in order of exact, Omega, insertion-order NOLTIS and reversed NOLTIS. The suite also checks the two-by-two corpus and mixed-cover control.

## How often the structure appeared in production graphs

On the measured builds, polynomial certificates covered 1,831,718 of 1,843,382 Omega visits (99.37%) and 4,335 of 4,338 Squalr visits (99.93%). Most visits offered no choice. Restricting the denominator to graphs with alternatives gives 394,674 of 406,338 Omega visits (97.13%) and 455 of 458 Squalr visits (99.34%). Each certified cost agreed with the independent byte oracle. On these inputs the oracle also solved the remaining cases and all captured production proposals reached the minimum before placement.

The paired-choice structure was rare. Just 115 Omega visits and three Squalr visits qualified with a binary edge. In none of these did two edges share a producer after removing edges with a nonpositive endpoint weight. This gives no evidence that production needs a general matching solver for these workloads. The percentage outside the recognized classes is an upper bound on fallback frequency for this particular classification. A rejected graph might have an entirely different cheap certificate.

| Visit classification | Omega x86-64 | Omega Arm64 | Squalr x86-64 | Squalr Arm64 |
| --- | ---: | ---: | ---: | ---: |
| Empty | 19,466 | 2,339 | 1 | 1 |
| Single-choice classes | 913,799 | 501,440 | 2,036 | 1,842 |
| Independent choices | 123,879 | 45,261 | 92 | 81 |
| Unary adjustments | 118,296 | 65,000 | 138 | 133 |
| Binary cover, no interaction left | 39 | 76 | 0 | 3 |
| Interacting cover | 0 | 0 | 0 | 0 |
| Forest DP after cover rejection | 41,601 | 522 | 6 | 2 |
| Outside the certificates | 10,547 | 1,117 | 0 | 3 |
| Uncaptured | 0 | 0 | 0 | 0 |
| Certified distinct keys with choices | 8,098 / 8,252 | 6,677 / 6,978 | 100 / 100 | 92 / 95 |

[Replay](../bytes/byte_replay/byte_replay.rs) groups by architecture and serialized graph, then weights by the number of static visits. Empty visits include no live demanded computation. Independent choices have no optional producer. Unary adjustments allow several uses of a producer if each demand considers only one optional producer. Binary cases are classified first even if tree DP could also apply. Where cover reduction rejects a graph, the forest check requires each optional class to have at most one distinct parent across all alternatives. After charging required classes once, only disjoint optional subtrees remain, so bottom-up DP is exact. Repeated operands count once. A second walk checks the chosen plan. Classification uses no search result to choose a tile. Search serves as an independent cross-check and validates input graphs. These are compatibility counts, not solver timings, execution frequencies or a claim about all instructions in a program.

### Capture and replay

- Omega uses the archived `source/application/build.omg` capture at `8c4ef6c8d1afd096997c1aaaad42caa3e7effc27` (trace SHA-256 `9ce13389573079fa1fd55dbfe5dc5daa3479c390e2677de19080caeddd36e895`). Linux x86-64 and Windows x86-64 are pooled. Arm64 is Linux. A fresh macOS Arm64 build at `892572d6c814` timed out after 560 seconds before selection and contributes no data.
- Squalr uses the [scanner harness](../measurements/region_measurements.md) at Omega `892572d6c814` with unchanged Squalr `9aab77fbc7d00cd18859728052115e8b112e8dc3`, Windows x86-64 and macOS Arm64. Use the harness template and path substitutions documented there. The Windows manifest guarantees AVX2, FMA, SSE4.2, PCLMULQDQ, SSSE3 and SSE4.1 on a supporting host. The later `7bca9ab7b97` failed an AVX-related proof on macOS Arm64 and `920ad220e3ea` reached an x86 register access outside that target. Their separate successful Windows runs had 3,758 and 3,767 visits respectively. Every visit on each qualified, with no binary edge. Neither is pooled into the paired results.
- Set `OMEGA_DAG_COVERAGE=1` for both capture and replay. Use the instrumented [byte capture](../measurements/byte_measurements.md) at each stated revision and a fresh build directory. Replay individual files with this revision of the tests. The inventory checks account for revisits and reported no missing input functions. No program was timed for selection quality.

```sh
export OMEGA_LIBRARY_ROOT="$PWD/source/library" OMEGA_DAG_COVERAGE=1
timeout 1200 mbx build -p omega -p selected-instructions-to-selected-instructions --features selected-instructions-to-selected-instructions/dag-bytes < /dev/null
timeout 3600 target/debug/omega build --timings-tsv --stats --target linux_x86_64 --target linux_arm64 --target windows_x86_64 --build-dir build/compiler-capture source/application/build.omg < /dev/null 2>application.trace
timeout 180 target/debug/omega build --target windows_x86_64 --build-dir build/scanner-x64 "$scanner_manifest" < /dev/null 2>scanner-x64.trace
timeout 180 target/debug/omega build --target macos_arm64 --build-dir build/scanner-arm "$scanner_manifest" < /dev/null 2>scanner-arm.trace
timeout 400 env OMEGA_DAG_TRACES="$trace" OMEGA_DAG_COVERAGE=1 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::compare_production_traces -- --nocapture < /dev/null
```

## Bounded-width certificates

The original cover and forest checks leave shared optional computations unresolved. [The width check](../bytes/byte_replay/width.rs) solves the remaining interactions by remembering only the choices on the boundary of each eliminated class. Replay reports both classifiers independently. The width counts include every captured key with alternatives, grouped by target. They measure the minimum additive byte cost before output copies and placement. These checks run only in tests.

**Find requirements through alternative paths.** In operand-first order, associate each class with itself and the intersection, over its alternatives, of the union of its operands' required sets. Union the results for the roots. Every member must occur. Conversely, to avoid a class absent from that union, consistently choose an avoiding alternative at each reachable class that can avoid it. Acyclicity makes this simultaneous choice legal even with shared operands. Also make each free leaf available, since materializing it costs nothing.

**Remove redundant alternatives.** Within a class, an alternative can replace another if it costs no more and needs a subset of the other's optional operands. Every newly accessed required operand is already available. Unused optional work can be discarded. Keep one representative of equal price and requirements. This preserves the minimum byte cost, but can change the set of ties. Latency, lifetimes and physical placement can distinguish those ties.

**Solve the remaining constraints.** Give each class a state per remaining alternative plus an absent state for optional classes. Charge each selected state once. For each parent and optional child, forbid choosing a state that needs the child while leaving the child absent. A legal plan gives a feasible assignment after the substitutions above. Conversely, walk an assignment from the roots and drop unused states. This can only reduce its cost, so the two minima agree.

At each step eliminate a class of minimum degree, stopping without a certificate if that degree exceeds two. For each assignment to its neighbors, minimize its own price plus all incident tables over its states. Replace those terms with the resulting table on the neighbors. A two-neighbor table links those neighbors for subsequent steps. This substitution preserves every conditional optimum. Follow the recorded choices backwards, trim to the roots and independently verify the price. Each resulting table has at most the square of the maximum domain size in rows. The test limits inputs to 64 classes and 15 alternatives per class and reports unsupported cases separately. A failed width check says nothing about the other solvers.

### A real width-three obstruction

The [Arm64 shared-constant fixture](../../../tests/fixtures/byte_oracle/positive/shared_constants/graph.txt) comes from the successful desktop `gui--dungeon_crawler_models` capture at Omega `8c4ef6c8d1af` (trace SHA-256 `93711bc292e814d5d259e6bacf8cfaedf5f30887af8f42b3d9ad99a575a16c00`). Three output classes can combine a low byte with either of two shared high parts. Each low byte can also use 256. Contract the three low-byte classes into their respective consumers. This leaves a complete three-by-three bipartite subgraph between the three outputs and the two high parts plus 256. Eliminating the leaves and then the low-byte classes leaves a minimum degree of three. Eliminating a degree-two vertex joins its neighbors, just as contracting one incident edge would. This cannot increase the minimum width. The resulting core rules out width two regardless of elimination order.

At the captured prices each direct low byte costs four bytes, the same as a subtraction that also needs 256. Removing the dominated alternatives leaves width two. The solver and enumeration agree on 28 bytes. Raising just the three low-byte constants to eight bytes in the test keeps the optimum at 28 but restores the width-three obstruction. These synthetic prices test refusal and do not describe an Arm64 encoding.

Run the fixture and its controls with `timeout 180 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::width < /dev/null`. The capture commands above also report `DAG width`, with separate key and visit counts for zero, one and two remaining neighbors and unsupported graphs.
