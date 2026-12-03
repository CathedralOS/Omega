# Epsilon evaluator edge profile

This document derives the explicit resource, request, and observation profile
of the currently composed Epsilon evaluator edge against the selected lower
chain: the Beta-authored Gamma evaluator executing a Delta-compiled
`ConformanceBytesV1` receipt under `GammaComposedV2`. It satisfies the
EPSILON-EVALUATOR obligation to name one explicit profile with exact and
adjacent refusals; every refusal below publishes no Epsilon observation.

The profile covers the *diagnostic* edge: the private tagged result produced
by the bound execution driver. The realized section-11 request and
observation envelope is now
[`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md): the same packed closure plus the
bound canonical entry source compiles to the canonical receipt that consumes
the EREQ envelope and publishes canonical observations or EEOUT refusal
frames. This document remains the diagnostic edge's record; the entry
document carries the canonical profile. Nothing in either grants an Epsilon
judgment beyond the evaluator's checked coverage, adds an Epsilon language
bound, or restores an Epsilon Alpha backend.

## Selected composition

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Gamma evaluator tape `gamma_evaluator_bytecode.tape` | 8,447 | `b2d35f99f8886985306dba1c5bc5309fb2c389b1c80b1fe79b79ed69f7042a0a` |
| packed Epsilon evaluator closure | 622,547 | `ea40be3725182119158e0a8ecd72ff72dcba5aa42be2488cd6cb0503b7f55639` |
| execution driver `execution_driver.delta` | 2,150 | `ab79416b4278d3b132a4fd432485f1b90e868c0549af96e604e2e8da570d1baa` |
| Delta support section | 4,301 | `439fef90e10007baec81920e84b89f50ad815a27af80499e4240e1dcd55f9243` |
| reconstructed evaluator receipt | 701,880 | `f1388f3008bb1a13ae1b6e726508f9d491dcee4f1dfbc4ec95be2489f0b71e91` |

Compilation of the packed evaluator plus driver plus the bound support
section through the bound Delta compiler (`DCREQ`, profile 1) reconstructs
exactly the receipt. The [materializer](../../../tools/bootstrap/epsilon/evaluator_env.sh)
checks the library, driver and receipt identities. On macOS
arm64 the reconstruction took 222.770 seconds at the measured revision; that
is a host measurement, not a profile bound.

The receipt's first declaration is `(def $application () Int 1)`, so the
Gamma evaluator classifies it as an application program: its failures map to
the generated-program status block, and its published bytes are exactly its
declared result buffer.

## Request

The edge consumes one Gamma evaluator request:

```text
0..4    little-endian u32 receipt length = 701,880
4..     exact receipt bytes
...     sealed input = the private driver frame:

        0..4    little-endian u32 declared source length
        4..     exact Epsilon source bytes
        ...     all remaining bytes as sealed stdin
```

The evaluator realizes the receipt's sealed input as a lazy tag-3 rope view;
the driver validates `frame >= 4` bytes and `declared length <= frame - 4`,
then forms a checked `EpsilonSourceView` over `frame[4 .. 4 + length)` and
starts the Console cursor at `4 + length` in that same frame. A frame
that fails either check produces the private `MalformedRequest` tag `05` -
an ordinary published diagnostic result of the private adapter contract, not
an Epsilon rejection, trap, or resource verdict.

## Observation

A status-zero invocation publishes exactly the driver's returned rope:

| Tag | Result | Payload |
| --- | --- | --- |
| `00` | Exit | four-byte little-endian signed `i32` exit code, then exact stdout |
| `01` | Trap | one closed trap-kind byte, then exact stdout prefix |
| `02` | Reject | one closed rejection-reason byte, then four-byte source offset |
| `03` | Internal | four-byte source offset |
| `05` | MalformedRequest | none |

Every refusal below returns a nonzero process status with empty stdout: no
tagged result, no partial stdout, and therefore no Epsilon observation of
any kind. Divergence is actual evaluator nontermination; the selected
profile has no observation-step counter, consistent with section 11.

## Exact resource counters

The evaluator owns no internal budget today; every dynamic resource is a
counter of the selected lower chain, consumed by the running receipt. Each
counter names its owner, limit, refusal observation, and witness.

| Counter | Owner | Limit | Refusal | Witness |
| --- | --- | ---: | --- | --- |
| complete request | Gamma evaluator | 137,363,456 bytes | status 253, empty stdout | adjacent pinned by the Gamma request-extent gates (the V4-era 16,777,217-byte witness predates AlphaBootstrapV5) |
| sealed input | `ConformanceBytesV1` adapter | 4,194,304 bytes | status 253, empty stdout | exact/adjacent executed below |
| driver frame fields | private driver | `frame >= 4`, `length <= frame - 4` | tag `05` | exact/adjacent executed below |
| published observation | `ConformanceBytesV1` adapter | 4,194,304 bytes | status 254, empty stdout | adjacent refusal pinned by [`tests/bootstrap/interpreted/delta/staged-compiler/run.sh`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/staged-compiler/run.sh) (`bytes_concat` doubling over a 2,097,153-byte input) |
| cumulative immutable pairs | Gamma evaluator | 3,422,453,760 nodes | status 252, empty stdout | exact boundary no longer executable in gate time; [`tests/bootstrap/proofs/heap-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/heap-boundary/README.md) crosses the retired V4 arena and the evaluator-level exhaustion fixture is retained opt-in below |
| live call contexts | Gamma evaluator | 256 contexts | status 250, empty stdout | exact/adjacent executed below |
| temporary value stack | Gamma evaluator | 524,288 entries | status 250, empty stdout | dominated by the context bound in this composition |
| lexical environment rows | Gamma evaluator | 131,072 rows | status 250, empty stdout | dominated likewise |
| nested source lists | Gamma evaluator census | 255 levels | status 3 at census, before the marker classifies | fixed property of the admitted receipt source |
| buffered output | Gamma evaluator | 135,266,304 bytes | status 254, empty stdout | unreachable here: the adapter's tighter output bound always refuses first |

Two bounds therefore dominate this composition by construction:

- The adapter's 4,194,304-byte sealed-input bound binds before the request
  extent can: the largest admitted request is `4 + 701,880 + 4,194,304 =
  4,896,188` bytes, far below 137,363,456. The request extent refuses only
  requests the adapter would already refuse, so it is a dominated outer
  bound - still pinned by the executed adjacent witness.
- The adapter's 4,194,304-byte output bound binds before the evaluator's
  135,266,304-byte buffered-output limit for the same reason.

Effective Epsilon-facing extents follow directly: `source + stdin <=
4,194,300` bytes, and a published `Exit` observation carries at most
4,194,299 stdout bytes after its five-byte tag/code header.

## Storage account

Under [section 10](../LANGUAGE.md#10-resource-classification), the profile
accounts for what the evaluator actually allocates, not for hypothetical
dense storage. The receipt realizes every Delta value - syntax nodes,
checked ledgers, runtime roots, values, snapshots, views, the input cursor and
output ropes - as nodes in the evaluator's cumulative immutable pair arena.
Gamma cannot reclaim pairs, so demand is the sum of checking-phase and
execution-phase allocations.

Sparse runtime storage keeps declared extents exact without dense
allocation:

- `epsilon_runtime_array_index_valid` enforces the declared extent `E in
  1..2147483647` on every access; unwritten indexes read the typed zero home
  and allocate nothing.
- An indexed store first reads the selected path, validating its extent,
  split points and leaf. Reconstruction uses the same immutable parent
  snapshots. `epsilon_runtime_array_insert` rebuilds at most 31 midpoint
  partitions and shares the untouched sibling at each split. A run of empty
  siblings is represented by one checked interval around its occupied branch.
- Record field updates rebuild a path in an AVL tree ordered by checked
  field identity. Each update copies O(log F) nodes for F stored fields.

The workload measurements below used the earlier 721,484-byte diagnostic receipt on macOS arm64.

| Workload | Observation | Time |
| --- | --- | ---: |
| `[i32; 2147483647]`, two writes and seven reads across the extent | `00` + exit 0 + stdout `A` | 1.43 s |
| `[i32; 2147483647]`, 5,001 scattered updates then `values[0] == 0` | `00` + exit 0 + stdout `B` | 151.25 s |
| `[i32; 4]`, 20,001 sequential updates then exact final cells | `00` + exit 0 + stdout `A` | 505.66 s |

The first workload cannot execute under any dense realization - the declared
extent alone would exceed the arena - so its exact result demonstrates the
sparse account. The last two show declared bounds and value semantics
remaining exact under cumulative per-update allocation. Their refusal mode
is pair-arena exhaustion: `status 252` with empty stdout, the same boundary
[`tests/bootstrap/proofs/heap-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/heap-boundary/README.md)
executes at the whole-node maximum and one
beyond. The direct evaluator-level 252 witness is now executed:
[`tests/bootstrap/interpreted/epsilon/pair-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/pair-boundary/README.md)
runs a bounded sparse-write loop as the admitted control beside its
unbounded counterpart, which drove the canonical evaluator receipt's
execution phase to the refused 40,265,319th pair node — status 252, empty
stdout, empty stderr, 4,250.673 seconds on macOS arm64. The derivation
above predicted the boundary; the gate now records the refusal.

## Refusal witnesses

The recorded macOS arm64 timings below used the earlier 721,484-byte diagnostic receipt.

| Boundary | Exact (admitted) | Adjacent (refused) |
| --- | --- | --- |
| sealed input extent | `4,194,304`-byte frame: status 0, tagged `02` rejection of the empty declared source (the ~4.19M-byte stdin rope fits the arena) in 664.88 s | `4,194,305`-byte frame: status 253, empty stdout in 1.42 s |
| request extent | 137,363,456-byte request frame admitted past the extent check; the tighter adapter bound always refuses first in this composition | 137,363,457-byte request frame: status 253, empty stdout (pinned by the Gamma profile; the recorded 16,777,216/16,777,217-byte executions are V4-era measurements) |
| driver source-length field | declared length equal to the remaining frame: executes to `00` + exit 0 + `A` | declared length one beyond the remaining frame: tag `05` |
| live call contexts | 34 nested non-tail machine calls: `00` + exit 34 + `A` | 35 nested calls: status 250, empty stdout, ~1.6 s |

Each Epsilon invocation used several Gamma contexts in that run. The
256-context bound admitted 34 nested machine calls and refused the 35th
before any observation. It is not an Epsilon language limit; a different
receipt may shift it.

Refusals inherited from the lower chain rather than re-executed on this
diagnostic receipt: the
adapter output extent (254) and authored-trap (249) statuses are pinned by
[`tests/bootstrap/interpreted/delta/staged-compiler/run.sh`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/staged-compiler/run.sh);
the pair-arena maximum (252) is pinned
exact/adjacent by [`tests/bootstrap/proofs/heap-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/heap-boundary/README.md)
and executed directly at the canonical evaluator edge by
[`tests/bootstrap/interpreted/epsilon/pair-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/pair-boundary/README.md);
evaluator-owned statuses 1,
2, 3, 4, and 248 belong to scalar, pre-application, and unclassified paths
of [`bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md`](../../gamma/interpreter/EVALUATOR_PROFILE.md),
and status 132 remains the
Alpha VM's illegal-instruction refusal, never an Epsilon outcome.

## What remains open

This profile discharges the derivation leg only: one explicit
resource/request/observation profile, its counters, deterministic refusal
witnesses, and the rule that every resource or transport refusal publishes
no Epsilon observation. The evaluator-entry leg is now realized separately
in [`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md): a versioned EREQ request
envelope, canonical observation grammar, and EEOUT refusal frame bound to a
canonical receipt, still within the evaluator's current construct coverage.
That document also carries each lower-chain refusal status to the outer
`Incomplete` at the edge boundary; the envelope classifies every named
refusal path, so no evaluator-internal budget layer was needed. The last two
legs are now exercised gates on that unchanged canonical composition:
[`tests/bootstrap/interpreted/epsilon/d-composition/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/d-composition/README.md)
checks and executes the whole 569,920-byte D closure — all eight manifested
members — through the canonical edge, including D's own
`OmegaScalarCompiler::compile` publishing the exact emitted Alpha tape
(8e63b21300), and
[`tests/bootstrap/interpreted/epsilon/refinement/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/refinement/README.md)
refines `RunEpsilon` over the exact D closure member sources byte-for-byte
with discriminating member mutations spanning every member (fc23c46e4f).
What remains under EPSILON-EVALUATOR is the standing conformance clause:
witnessed checking/runtime defects are corrected when a D slice or contract
control witnesses one, and none is recorded.
