# Production F — Predicting joint layout from single decisions

Two individual text savings can cross the same alignment boundary. Adding
their final deltas then counts it twice. We predicted the size of a new
Squalr ARM64 combination by adding changes before final alignment. It saved
16 bytes as predicted. Adding the three final deltas predicted 32.

The historical `trial/context.rs` test oracle used static measurements only. It
does not prune the [frontier](frontier.md) or change selection or publication.

## Model and limitations

Each bit keeps one region's input. Each region in a group belongs to a
different machine. Measure the ordinary program and the three single vetoes.
Assume that a machine's body depends only on its own bit and that the other
functions stay fixed. Round each x86-64 body up to 16 bytes independently.
Use the measured ARM64 word-aligned sizes directly. Add those changes to the
ordinary placed total to obtain a joint placement change Δ.

Assume the variable part of text ends at a single 16-byte boundary with a
fixed payload and fixed bytes after that boundary. For ordinary trailing
padding p in 0 through 15, the predicted change in text is

```text
16 × ceil((Δ − p) / 16)
```

Subtracting p measures the new end relative to the ordinary rounded end.
Round toward positive infinity even for negative changes. Retain every p
consistent with all three single measurements. Return all distinct predictions
across those values. An empty set contradicts the assumptions. Multiple sizes
mean the evidence cannot resolve the boundary. For example, if each single
adds four bytes without growing text, two together may add zero or 16.

This is a conditional model. The [literal pool](../../../../../03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/objects/body_object/byte_literals.rs)
also aligns entries and shares compatible literals. Changes to internal
padding, sharing, branch ranges or other functions can break the model.
The inferred p is an effective offset, not a measurement of literal padding.
Do not use this rule to combine changes within one allocation problem.

## New comparison on Squalr ARM64

Using the [earlier measurements](production_f.md#squalr-machines-98-and-242)
and [screen results](screen.md), we recorded the following predictions
before measuring the combined group. The first two bits reproduce an earlier
pair, and the last two reproduce another. The new pair is 159 with 98.
The new triple covers all three. All eight rows matched.

| Mask | Inputs kept | Placed | Add final deltas | Predicted and observed PE text |
| ---: | --- | ---: | ---: | ---: |
| 0 | Ordinary | 47160 | 47456 | 47456 |
| 1 | 159 | 47168 | 47456 | 47456 |
| 2 | 242 | 47152 | 47440 | 47440 |
| 3 | 159, 242 | 47160 | 47440 | 47456 |
| 4 | 98 | 47156 | 47440 | 47440 |
| 5 | 159, 98 | 47164 | 47440 | 47456 |
| 6 | 242, 98 | 47148 | 47424 | 47440 |
| 7 | All three | 47156 | 47424 | 47440 |

Keeping 98 saves four placed bytes and crosses the boundary. This constrains
p to 12 through 15. Keeping 159 adds eight bytes. Combining them leaves
four extra placed bytes, which fit. Keeping 242 then removes eight bytes,
reaching the smaller text size again. The frontier published mask 2 by its
tie rule. A separate forced mask 7 publication matched its own probe digest.
The file remained 54784 bytes throughout.

The [fixture](../../../tests/fixtures/graph/context/placement/measurements.csv)
also includes the four prior screen groups. The suffixes x and a mean
x86-64 and ARM64. The prefixes d and s mean Dungeon and Squalr. Body
columns follow the sorted site keys in least-significant-bit order.
For each group only masks 0, 1, 2 and 4 supply the model. It uniquely
predicted all 20 multi-bit rows. Adding final deltas matched 14. These
are repeated observations on two programs with overlapping groups, not
20 independent samples. No estimate of out-of-sample accuracy follows.

## Why local scheduling is insufficient

For the selected scalar sequences, count a unit per instruction including
copies. The depth of a definition is one plus the greatest earlier depth of
its inputs in this region, using zero for external inputs. Count an internal
value at each boundary from its definition up to its last in-region use.
Sum across boundaries for the overlap column. This excludes external live
ranges, register constraints, forwarding and post-allocation copy removal.

| Site | Depth, input → rewrite | Overlap, input → rewrite | Function bytes, input → rewrite |
| --- | ---: | ---: | ---: |
| Dungeon x86-64 404 | 3 → 2 | 8 → 4 | 754 → 786 |
| Squalr ARM64 159 | 13 → 2 | 31 → 1 | 256 → 248 |
| Squalr ARM64 242 | 2 → 2 | 7 → 21 | 164 → 172 |
| Squalr ARM64 98 | 2 → 1 | 1 → 0 | 292 → 296 |

For [Dungeon 404](production_f.md#dungeon-machine-404), the admitted
function peak stayed at 14 while interference edges rose from 1072 to
1102 and spill traffic rose from 112 to 144 bytes. A rule that discards
the input on local depth and overlap alone loses the smaller code here.
A longer sequence can still be profitable. These traces have no execution
frequencies or cycle measurements. They cannot decide runtime profitability.

## Reproduction

Use the compiler, Squalr manifest and fresh-directory protocol from
[the screen study](screen.md#reproduction) at research revision
`018d2b08e49` on base `ca2d951fe80`. The experiment reused that binary on
Linux. For the additional group set

```sh
keys='159.0.39.22.13250819233289549392,242.0.0.11.10586362179649023160,98.3.27.6.16878524755875839595'
export OMEGA_GRAPH_FRONTIER="$keys"
```

Replace the inline screen setting with this list. For the independent
publication unset `OMEGA_GRAPH_FRONTIER`, set `OMEGA_DAG_TRIAL="keep,$keys"`
and use another fresh directory. Both publications passed both validators.
LLVM reported 0xb950 text bytes. The independently published triple had
BLAKE3 `c2df8b179e8691b11aa8d2e1f0168a74fa11091207f8ce75c33061c43d0ce57d`.
The Windows programs were not executed.

Read columns three and six of each placement record as section offset
and placed extent, column four as body length. Sum extents between probes.
Take text and file sizes from the closing measurement. Run the oracle with

```sh
CARGO_PROFILE_TEST_OPT_LEVEL=0 timeout 450 mbx test \
  -p selected-instructions-to-selected-instructions \
  --features dag-trial,dag-bytes --lib aegraph::trial < /dev/null
```
