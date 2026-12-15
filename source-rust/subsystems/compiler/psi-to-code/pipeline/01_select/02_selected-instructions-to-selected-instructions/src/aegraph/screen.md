# Production F — Choosing which graph inputs to preserve

The [bounded frontier](frontier.md) needs a small set of choices to measure.
Manual keys depend on the compiler build and already knowing where to look.
Setting `OMEGA_GRAPH_FRONTIER=screen` in a graph-probes build lets the Rust
compiler nominate up to three sites from an ordinary compilation. It still
compares every subset through final layout. Production policy is unchanged.

For a lower probe budget see [single-site comparison](singles.md).

## Selection rule

Only consider selected replacements with known byte prices and a strictly
positive predicted saving. Use the actual outcome after lookback. The input
price covers the local region, so the analysis below uses ordinary selection
with lookback disabled.

1. Keep the widest input by instruction count. A large region allows more
   opportunities to reorder producers and extend live ranges.
2. Among regions that remove at least one scalar `CopyI64` and retain at
   least one, take up to two other keys with the most remaining copies.
   Many surviving copies leave room for coalescing to change.
3. For equal widths prefer the larger estimated input byte count. Break
   remaining ties in either ranking by smaller predicted saving, then ascending
   site string. A smaller gain has less margin to absorb downstream costs.

The screen stores one width leader and three copy leaders. Removing the
width leader from the second list can consume at most one slot. Since each
ranking has a total order for unique keys, retaining those prefixes gives
the same result for every worker order. The frontier checks site uniqueness
and that each counterfactual actually changes the requested outcomes.

The discovery image must agree with mask zero in both lengths and digest.
The final publication must reproduce the winner. With three keys this costs
one discovery, eight probes and one publication from retained Psi. With no
eligible sites the research request reports an error. The normal compiler
does not perform these runs.

This rule ranks uncertainty. It cannot prove that a discarded alternative
is dominated. Equal prices, unknown costs, rejected proposals and most
interactions remain outside its scope. Only the measured comparison carries
the [two-size guarantee](frontier.md#what-the-comparison-guarantees).

## Calibration and controls

The historical runs below predate the input byte tie-breaker.

The motivating cases influenced the rule. These numbers measure recovery
of known examples, not predictive accuracy on unseen programs. We used the
four ordinary [frontier traces](frontier.md#windows-cross-builds-on-linux)
from `b9fd92e744e`. For each, take the local accepted proposals with known
strict byte gains before the first mask result. Count scalar copies on each
side. No target names, machine numbers or layout measurements enter the rule.

| Windows cross-build | Eligible | Width leader | Copy leaders |
| --- | ---: | ---: | --- |
| Dungeon x86-64 | 177 | 404 | 351, 228 |
| Dungeon ARM64 | 108 | 404 | 228, 260 |
| Squalr x86-64 | 238 | 611 | 242, 366 |
| Squalr ARM64 | 188 | 159 | 365, 242 |

The columns identify machines. The actual interventions use complete site
keys. For the earlier [28 individual comparisons](production_f.md) within
Dungeon machine 404 and Squalr machines 98 and 242, three vetoes reduced
placed bytes. The original and later traces matched on coordinates, widths,
gains and copy counts after excluding revision-specific digests.
Using the same budget of three per whole program and target gave these results.

| Ranking | Known placed regressions nominated |
| --- | --- |
| Largest predicted savings, then ascending key | 0 of 3 |
| Widest inputs, then smaller saving and ascending key | 1 of 3 |
| Width and remaining copies | 2 of 3 |

The missed site, Squalr ARM64 machine 98, retains four copies after
removing one. Its single veto reaches the same aligned text length as the
selected machine 242 veto. The screen recovers the known size benefit even
though it misses a genuine local regression. Most of the 711 eligible
choices have no individual counterfactual label. An unmeasured site is
never counted as a true negative.

## Whole-program verification

We independently ranked the ordinary traces and supplied the keys to the
existing frontier at `b9fd92e744e`. The integrated build at `018d2b08e49`
(base `ca2d951fe80`) selected the same keys without input lists. The text
length, file length and image digest matched for all 32 masks. Both stage
validators passed on each publication. LLVM section headers confirmed the
text lengths. All four files compared byte for byte equal to the earlier
[manually chosen results](frontier.md#windows-cross-builds-on-linux).

| Case | Text bytes by mask 0 through 7 | Winner | File bytes |
| --- | --- | ---: | ---: |
| Dungeon x86-64 | 26194, 26194, 26194, 26194, 26162, 26162, 26162, 26162 | 4 | 29696 |
| Dungeon ARM64 | 21080 for all masks | 0 | 24576 |
| Squalr x86-64 | 56462, 56462, 56462, 56462, 56478, 56478, 56478, 56478 | 0 | 64000 |
| Squalr ARM64 | 47456, 47456, 47440, 47456, 47456, 47456, 47440, 47456 | 2 | 54784 |

Eight nominated sites were outside the 28 earlier individual probes.
None improved text when vetoed alone. Keeping the input of Squalr x86-64
machine 611 grew its body from 588 to 594 bytes. Padding rose from four to
14 bytes, so the frontier avoided a 16-byte regression.

A new interaction appeared on Squalr ARM64. Machine 159's single veto
appears neutral in final text. Its eight extra bytes cancel the eight
saved by vetoing machine 242. The changes add at placement, then cross
a 16-byte boundary at the [aligned literal pool](production_f.md#squalr-machines-98-and-242).

| Kept inputs | Machine 159 | Machine 242 | Total placed | PE text |
| --- | ---: | ---: | ---: | ---: |
| Neither | 248 | 172 | 47160 | 47456 |
| 159 | 256 | 172 | 47168 | 47456 |
| 242 | 248 | 164 | 47152 | 47440 |
| Both | 256 | 164 | 47160 | 47456 |

A tie in final text can hide a change in the number of bytes available
before the next alignment boundary. A future summary for joint decisions
should preserve the unrounded extent. This study measures static size on
Linux cross-builds. It does not establish runtime or compilation speed.

See [joint layout prediction](context.md) for the test of combining unrounded changes.

## Reproduction

Use the manifests, harness revision and separate fresh directories from
[Production F](production_f.md#protocol). From the checkout root on Linux
set `manifest` and `target` per row, then run

```sh
export CARGO_PROFILE_DEV_OPT_LEVEL=0 CARGO_PROFILE_TEST_OPT_LEVEL=0
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
timeout 980 mbx build -p omega -p native-compiler \
  -p selected-instructions-to-bound-framed-machine \
  --features graph-probes,allocation-research \
  --config 'profile.dev.package.terminal-semantics.opt-level=0' < /dev/null
trial=$(mktemp -d)
OMEGA_RECOVERY_TRACE=1 OMEGA_GRAPH_FRONTIER=screen timeout 840 \
  target/debug/omega build --timings --validator FixedFrameCorrespondence \
  --validator TargetOperationCorrespondence --target "$target" \
  --build-dir "$trial/out" "$manifest" < /dev/null \
  > "$trial/stdout" 2> "$trial/trace"
grep '^frontier' "$trial/trace"
llvm-objdump -h "$trial/out/omega-program.exe"
timeout 800 mbx test -p native-compiler \
  -p selected-instructions-to-selected-instructions \
  --features graph-probes,dag-trial,dag-bytes --lib -- frontier aegraph::trial < /dev/null
```

The first list shows discovery order. The second sorts keys as strings
for mask assignment, least significant bit first. A set bit keeps the
input. Each measured row closes one probe. Sum the last column of its
`placed` rows to check placement independently of the final text section.
