# When to combine completed predicates

The [interaction study](optimization_interactions.md) found that combining checks earlier removed a scanner's spills. A second program exposes a limit of that rule. In [masked pattern search](../../../samples/programs/collections/masked_pattern_search/main.omg), the same number of predicate words can cross the same *number* of calls and still produce **32 or 352 spill bytes** on Windows. Their lifetimes cross different calls. Combining the first four results once removes every spill on both targets and leaves each text section the same size.

We added two test-only experiments. One constructs an ordered Boolean prefix and checks the schedule independently. The other assigns a group of copy partners to one register when pairwise exchanges run out of options. Normal compilation and [Build selection](../../spec/build/optimizations.md#exact-selection) remain unchanged.

## What the prefix may consume

Consider ten completed Boolean results followed by two reads under short circuit. After computing the first four, bind their conjunction. Keep computing the other six even when the conjunction is false. Use the saved conjunction first in the final guard. The two array reads still run only when their preceding checks pass.

The [planner and verifier](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/pressure_order/predicates.rs) take a straight-line trace of original events. Each candidate is a single-use, immutable Boolean snapshot or equality of a completed unsigned word with a literal. The trace producer must establish those facts. An event index pins the snapshot. A mutation or call cannot stand in for a snapshot. Opaque lazy suffixes retain their identity and order. The operator stays fixed throughout a conjunction or disjunction. Mixed operators, duplicate operands, missing evidence and oversized traces decline. Only completed values are eligible. The trace cannot advance a call, index operation, trap or proof obligation.

The planner consumes the longest available prefix in guard order. At a call, suppose `ready` snapshots have completed and the first `prefix` consecutive tests are available. A left prefix can replace at most `prefix` words with one, so at least `ready − max(prefix − 1, 0)` words must survive. A separate checker tracks identities with a bit set and checks each event, consumer and suffix. The earliest schedule attains this bound at every call. The trace limits are 256 events, 32 tests and 32 lazy terms. The caller can supply a smaller row budget. Delayed cuts have a separate legality check so that a legal but more expensive trace cannot claim a minimum.

**Scope of the proof.** Sum these live predicate words over the calls. This excludes unrelated values, call arguments, pending results, loops, register classes and ABI constraints. It proves the minimum of that sum for ordered prefixes. It gives no minimum for spills, text or elapsed time. The trace exercise uses explicit evidence. It does not infer immutability from spelling, transform the compiler's control-flow graph or grant permission to speculate a producer.

## Four application comparisons

We screened 1,975 terminal expressions. Sixteen entire chains passed a conservative source screen. Ten could shorten lifetimes across a statement containing a call. Leaving an opaque suffix in place identified nine further candidates. We generated source alternatives for four of the 19 and left the others unqualified. All four use conjunction. The disjunction evidence comes from tests.

Each row compares the original with accumulating each ready prefix. Spill counts cover static stores and reads, including mutually exclusive paths. Text is the complete PE `.text` or Mach-O `__text` section in bytes, including internal padding.

| Application | Predicate words summed over calls | Windows spill B | macOS spill B | Windows text Δ B | macOS text Δ B |
| --- | ---: | ---: | ---: | ---: | ---: |
| Masked byte scan | 135 → 18 | 80 → 0 | 0 → 0 | −32 | +48 |
| Record range search | 28 → 7 | 0 → 0 | 0 → 0 | +144 | +48 |
| Verified sorted insert | 6 → 3 | 0 → 0 | 0 → 0 | +48 | +16 |
| Masked pattern search | 90 → 18 | 48 → 0 | 16 → 0 | +48 | −16 |

This removed **144 static spill bytes** while adding **304 text bytes**. Six of eight images grew. The two initially spill-free programs account for 256 bytes of that increase. Expanding the generated bindings recovered each original expression modulo whitespace. Exhaustive comparison of all 12,560 Boolean vectors checked the result and order of visited leaves. These vectors cover arbitrary predicate outcomes. Native execution checks the actual sample inputs.

## The same pressure score can hide a regression

For masked pattern search we also generated eight single cuts and three periodic schedules. A cut after four consumes the first four results together, then waits until the original guard to consume the rest. Every two accumulates through terms 2, 4, 6 and 8. Each program makes the same 20 source calls before testing the final condition. All 45,056 additional truth-vector comparisons passed, including the two conditional reads. The following measurements come from a single compiler binary.

| Combine | Peak across calls | Sum across calls | Windows spill B | Windows text B | macOS spill B | macOS text B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original | 9 | 90 | 48 | 2,817 | 16 | 2,136 |
| After 2 | 8 | 74 | 32 | 2,817 | 0 | 2,120 |
| After 3 | 7 | 62 | 0 | 2,833 | 0 | 2,120 |
| After 4 | 6 | 54 | 0 | 2,817 | 0 | 2,136 |
| After 5 | 5 | 50 | 0 | 2,833 | 0 | 2,136 |
| After 6 | 5 | 50 | 0 | 2,849 | 0 | 2,152 |
| After 7 | 6 | 54 | 0 | 2,849 | 0 | 2,152 |
| After 8 | 7 | 62 | 0 | 2,881 | 0 | 2,168 |
| After 9 | 8 | 74 | 352 | 3,121 | 0 | 2,184 |
| Every 2 | 2 | 26 | 0 | 2,849 | 0 | 2,136 |
| Every 3 | 3 | 32 | 0 | 2,865 | 0 | 2,152 |
| Every 4 | 4 | 38 | 0 | 2,865 | 0 | 2,152 |
| Earliest | 1 | 18 | 0 | 2,865 | 0 | 2,120 |

After two and after nine have identical peak and summed predicate exposure. Their first Windows allocation failures each contain ten mutually conflicting domains restricted to eight views. The peak over **all** live words is 13 versus 14. The two transfers enforcing equalities in the first schedule become nine in the second. So even the same size clique can accompany very different recovery behavior. In the latter schedule, spill slots named 146 and 169 carry 48 bytes. Names 183, 185, 186 and 192 carry the other 304 bytes. These four identifiers lie outside the exhibited clique. Recovery can reuse a slot, so a slot name does not identify every value that passed through it. This evidence cannot price a legal rewrite from a coloring alone.

After nine on Windows, six slots account for 17 stores and 27 reloads. The two busiest blocks have many transfers between calls. The existing local scratch model prices 15 stores and 18 reloads under its window assumptions, leaving a modeled 88-byte opportunity. We have no evidence of a spare legal register for each such window. An independent interval calculation reproduced these minima. A residency interval for one slot saves each read after the first request and all but the final store. Disjoint intervals may use the same scratch register. Maximizing saved requests over the [four observed windows](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/tests/fixtures/allocation_traffic/positive/dirty_bypass/gaps.csv) saves 5, 1, 4 and 1 transfers. The earlier cut avoids the entire problem.

We tried a common source schedule subject to two requirements. Reduce spills on each target and never grow either text section. Among single cuts only two and four qualify. Four wins on spill bytes. Its Windows image has four additional disassembled instructions despite equal text size. The earliest schedule uses fewer preserved registers. These objectives can disagree. The table is a bounded counterexample and a regression input, without a runtime or global optimality claim.


## Moving copy partners together

The [register trial](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/home_assignment/compute/placement/recolor/exchange/groups.rs) starts with a legal assignment. It tries both endpoints of a broken copy and up to two unused caller registers accepted by both. It grows a group along copy edges, with room for 64 members. A single conflicting neighbor can wait for the group to vacate a legal register. A neutral rotation may make one more neighboring copy possible. A separate step can retire a preserved view by moving every user together. Replacing one user at a time can leave the save in place even when the entire group can move.

A group must improve the raw copy count without reducing the loop-weighted score. The target was already occupied or has zero preservation cost. The displaced neighbor takes a zero-cost home and any follow-up uses the original view. The trial checks the prepared register conflicts, including directed early writes. It undoes an incomplete move on exhaustion. The experiment limits inputs to 1,024 domains and 128-bit candidate masks. It caps charged visits at 8,192 per function. This bounds graph exploration. It does not count every machine operation, including scans of the fixed-size group, masks or occupancy array.

The [expression parser](../../../samples/programs/interpreters/expression_parser/main.omg) needs a rotation. For the captured ARM64 assignment, domain 5 moves from view 0 to 8, domain 6 takes 0 and domain 7 takes 2. This gains four copy matches and loses three. On Windows maze flood, the displaced domain can take view 48 only after its previous user joins the group on 44. In a separate unit-weight simulation, replacing the blocker immediately missed that case. Allowing only one fresh target missed the scanner prefix. Disabling the final follow-up missed both parser targets.

The prior experiment's eight counterexamples comprise six original application assignments, one ARM64 scanner prefix and one earlier-recovery pressure case. The last two are separate from the 2,930 original application assignments. The archived inputs omit loop depth. A synthetic weighted check makes one hot copy worth more than two cold matches. An alias check exercises a write to one view that would clobber a smaller overlapping view. These checks cannot establish production copy counts, spill bytes or runtime benefits for the register trial.

The Rust group search reached the independently established cost in **all eight** cases. Across the 2,930 fixed application assignments, it matched **2,921 of 2,921 known minima**. The six previously suboptimal assignments gained eight copy matches, with unchanged preservation cost. Nine assignments remain uncertified. Three of those gained a further nine matches. For wire protocol on ARM64, broken preferences fell from 15 to 14 in machine 326 and 34 to 27 in machine 196. Windows machine 196 went from 17 to 16. That makes 17 additional matches across nine assignments. The separate simulation using capture order found 16. The variants use different neighbor order and charge different amounts of work. They agree on the known optima.

## Reproduction and limits

The source screen used [the sample tree](https://github.com/CathedralOS/Omega/tree/84651436c3e45f02e200f29c30dc2c246e8a394e/samples/programs). To hold the allocator constant we used the [previous isolated compiler](optimization_interactions.md#replication), SHA-256 `4A8BBD76E53D3E58C14730FA74BF43557489C86F72A4CD934C6DD44C0E5A990B`, with no order or recovery switches. The 38 programs and variants each ran under target-specific Psi and on the corresponding native Windows x86-64 or macOS ARM64 host. Four verified-insert runs exited 58, the other 34 returned normally, and stdout and stderr were empty. The source alternatives were generated separately. The test-only compiler models were never part of the measurement binary.

From the repository root, set `packet` to the extracted follow-up directory. `runs` contains the original application problems copied from the earlier study. The optional inputs reproduce the trace and assignment comparisons. The small fixtures are built in.

```sh
timeout 2150 mbx clippy -p selected-instructions-to-bound-framed-machine --features allocation-research -p selected-instructions-to-selected-instructions --all-targets -- -D warnings < /dev/null
OMEGA_PREDICATE_REPLAY="$packet/boolean/trace.txt" timeout 1750 mbx test -p selected-instructions-to-selected-instructions --lib pressure_order:: -- --nocapture < /dev/null
OMEGA_GROUP_REPLAY="$packet/runs" timeout 1920 mbx test -p selected-instructions-to-bound-framed-machine --features allocation-research --lib research::solver::replay:: -- --nocapture < /dev/null
```

For a native trial, use a fresh build directory and capture directory for each target and source. For a pattern cut, copy the unchanged Build declaration from the baseline next to the new source. For example, with `compiler` pointing at the isolated binary and `input` at the sample directory, the Windows commands are

```sh
OMEGA_ALLOCATION_DIR="$capture" timeout 165 "$compiler" build --target windows_x86_64 --build-dir "$output" "$input/build.omg" < /dev/null
timeout 150 "$compiler" run --target windows_x86_64 --outputs "$capture/psi" "$input/build.omg" < /dev/null
timeout 35 "$output/omega-program.exe" < /dev/null
```

Repeat with `macos_arm64` and run the hash-checked Mach-O image on the ARM64 host. Code-section lengths come from image headers. The disassemblies count instructions independently. No timing inference follows from image size or static traffic.

Production would need snapshot and use evidence from the owning representation, preservation of proof and work identities across each control-flow edge, an explicit optimization policy for the new schedule, and whole-pipeline checks with actual loop weights and compilation budgets. The application results support keeping multiple legal cuts until spill, preservation and encoding costs can be compared.
