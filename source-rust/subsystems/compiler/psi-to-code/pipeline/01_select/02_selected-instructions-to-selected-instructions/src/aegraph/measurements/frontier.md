# Production F — Keeping both graph choices through image layout

A locally cheaper instruction sequence can introduce spills or prevent copy
coalescing. Alignment can hide the resulting change or amplify it. The
[original experiments](production_f.md) isolated these effects by hand.
The optional graph frontier now chooses between complete emitted images
from the same checked Psi input.

Use the [automatic screen](screen.md) to nominate keys from ordinary selection.

## What the comparison guarantees

Give the driver one to three accepted graph sites from an observation run.
Sort the keys as strings and assign bits starting at the least significant
bit. A set bit keeps that region's input. A clear bit lets the ordinary
selector rewrite it. Mask zero is ordinary selection. Each site must occur
once with the expected outcome. A kept site must actually veto an improving
proposal. Missing, duplicate or incompatible sites invalidate the comparison.
The keys identify input regions within this compiler build. Rediscover
them whenever the compiler, program or target changes.

For every mask, run native compilation through layout. Report all masks
for which no measured image is at least as small on both axes and strictly
smaller on one. Equal scores can represent different images. Retain those
ties in the report. The two axes are final text length and complete file
length in bytes. The publication rule is deliberately conservative.

1. Admit mask zero and every mask that strictly dominates it.
2. Minimize text, then file length, then the number of vetoes, then the mask.
3. Recompile the winner with the caller's normal reporting and stage
   retention. Require the site outcomes, both lengths and the whole-image
   BLAKE3 digest to agree before returning the result.

Mask zero guarantees a feasible reference whenever the experiment succeeds.
Every other eligible mask weakly improves both lengths. A mask dominating
the winner would itself be eligible and precede it in step 2, a contradiction.
All subsets are measured, so this argument requires no additivity or
monotonicity. With three keys the upper bound is eight probes plus one
publication. Images can be discarded after scoring each probe.

This is a conditional guarantee over the enumerated choices. Further
rewrites may respond to a veto. It does not prove global optimality,
equivalence of arbitrary rewrites or lower runtime. It leaves the local
extractor, revisit proof, production policy and source checker unchanged.
Only direct images are supported. The comparison cannot run alongside
another graph trial or the spill comparison.

## Windows cross-builds on Linux

Measured at `b9fd92e744e` (compiler base `3f3eeb9176b`). All four
published images passed both validators below. LLVM section headers
confirmed the selected text lengths. Each file matched the corresponding
independently published Production F image byte for byte with `cmp`.
The Windows programs were not executed. No timing claim follows.

| Manifest | Target | Text by mask in ascending order | Selected mask | File, all masks |
| --- | --- | --- | ---: | ---: |
| Dungeon smoke | windows_x86_64 | 26194, 26162 | 1 | 29696 |
| Dungeon smoke | windows_arm64 | 21080, 21080 | 0 | 24576 |
| Squalr | windows_x86_64 | 56462, 56462 | 0 | 64000 |
| Squalr | windows_arm64 | 47456, 47440, 47440, 47440 | 1 | 54784 |

Use these key lists in table order.

```text
404.0.62.10.6715237299100866426
404.0.46.11.2706231531841545993
242.0.3.8.8724561955793817996
98.3.27.6.16878524755875839595,242.0.0.11.10586362179649023160
```

The two Dungeon keys from the earlier study failed at mask zero. Their
logged proposals matched after excluding the changed accepted fact
identities. The comparison used fresh keys from the current traces,
with all identity checks intact.

On Squalr ARM64 all three nonzero masks reached the same text length.
The two single vetoes beat the pair on veto count. Sorting the keys puts
machine 242 first, so mask one keeps its input and leaves machine 98
alone. The selected image matches the earlier keep-B image. Adding the
two individual text savings would double the actual benefit. Both control
targets had different image digests at equal sizes and retained mask zero.

## Reproduction

Build as in [the Production F protocol](production_f.md#protocol) and use
the same Squalr harness revision. On Linux set `manifest`, `target` and
`keys` for one row at a time. Use a fresh directory because these environment
variables are outside the build cache key. Never reuse trial output for
production.

```sh
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
trial=$(mktemp -d)
OMEGA_GRAPH_FRONTIER="$keys" timeout 840 target/debug/omega build --timings \
  --validator FixedFrameCorrespondence --validator TargetOperationCorrespondence \
  --target "$target" --build-dir "$trial/out" "$manifest" \
  < /dev/null > "$trial/stdout" 2> "$trial/trace"
grep '^frontier' "$trial/trace"
llvm-objdump -h "$trial/out/omega-program.exe"
sha256sum "$trial/out/omega-program.exe"
CARGO_PROFILE_TEST_OPT_LEVEL=0 timeout 800 mbx test -p native-compiler \
  -p selected-instructions-to-selected-instructions \
  --features graph-probes,dag-trial,dag-bytes --lib -- frontier aegraph::trial < /dev/null
```

Read the trace in order. Each measurement closes the preceding native probe.
Use the printed sorted site list to decode masks. The final verified line
belongs to publication. Ignore timing data.

## Comparing equal-cost copy chains

Two copies from the same source can keep that register live longer than a
copy from the first destination. The local byte estimate can tie even when
one version removes a physical move or avoids an alignment boundary.

With graph probes enabled, set `OMEGA_GRAPH_FRONTIER=chain` to compare
one additional image against the literal winner. Discovery considers
locally rejected equal-byte proposals in nonzero blocks with up to four
operations. It keeps the first matching region per machine in block and
instruction order, capped at eight machines in numeric order. The candidate
uses ordinary selection outside those regions. It must reduce text, file
or occupied bytes in that priority order without growing text or file.
Publication independently checks the selected image and decisions.
A smaller image alone does not establish a runtime improvement.

### Testing a second chain

One function can contain two useful copy chains. With graph probes enabled,
set `OMEGA_GRAPH_FRONTIER=chain-pairs` to test a second region per machine
when there is room in the eight-site budget. Keep all first choices, then
fill spare slots in numeric machine order with the next distinct region
per machine. Mask 16 measures this extension of mask 8. If there are no
additional sites the mode performs the same work as `chain` after discovery.

The driver compares mask 16 against the winner of the existing chain and
literal comparisons. It uses the same size guard and verifies publication
independently. At most one extra native compilation is needed. The second
chain can remove an instruction from a path a workload never executes.
A smaller occupied body does not imply less executed work.
