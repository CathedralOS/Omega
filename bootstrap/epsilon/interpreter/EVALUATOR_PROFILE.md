# Epsilon evaluator edge profile

This document records the resource, request, and observation limits of the
diagnostic Epsilon evaluator running on the lower chain: the Beta-written Gamma
evaluator executing a Delta-compiled `ConformanceBytesV1` receipt under
`GammaComposedV2`. It fulfills the EPSILON-EVALUATOR requirement to document one
explicit profile with exact and off-by-one refusals; no refusal below produces
an Epsilon result.

This profile covers only the *diagnostic* entry: the private tagged format used
by the development execution driver. The canonical section-11 request and
observation interface lives in [`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md), where
the same packed closure plus the canonical entry source builds a receipt that
reads EREQ envelopes and emits canonical observations or EEOUT refusal frames.
Neither document extends Epsilon beyond what the evaluator checks, adds an
Epsilon language limit, or restores an Epsilon Alpha backend.

## Selected composition

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Gamma evaluator tape `gamma_evaluator_bytecode.tape` | 8,447 | `b2d35f99f8886985306dba1c5bc5309fb2c389b1c80b1fe79b79ed69f7042a0a` |
| packed Epsilon evaluator closure | 623,705 | `cc3cb7ad48a67d84befe2bb6b4cd3fc24135439498bd9584ef4d04ab4975113e` |
| execution driver `execution_driver.delta` | 2,150 | `ab79416b4278d3b132a4fd432485f1b90e868c0549af96e604e2e8da570d1baa` |
| Delta support section | 4,301 | `439fef90e10007baec81920e84b89f50ad815a27af80499e4240e1dcd55f9243` |
| reconstructed evaluator receipt | 702,709 | `a2bd1fd6e14b3ae99277f70fb4438c2856c9e836c86c3067906356befda38925` |

Compiling the packed evaluator, execution driver, and support section with the
Delta compiler (`DCREQ`, profile 1) reproduces this exact receipt. The
[materializer](../../../tools/bootstrap/epsilon/evaluator_env.sh) verifies the
library, driver, and receipt hashes. On macOS arm64, reconstruction took 222.770
seconds at the measured revision (a host timing, not a limit).

Because the receipt begins with `(def $application () Int 1)`, the Gamma
evaluator runs it as an application: failures map to the generated-program exit
codes, and stdout carries the returned result buffer.

## Request

The evaluator reads one Gamma request:

```text
0..4    little-endian u32 receipt length = 702,709
4..     exact receipt bytes
...     sealed input = the private driver frame:

        0..4    little-endian u32 declared source length
        4..     exact Epsilon source bytes
        ...     all remaining bytes as sealed stdin
```

The Gamma evaluator passes sealed input as a lazy tag-3 rope view. The driver
checks `frame >= 4` and `declared length <= frame - 4`, creates a checked
`EpsilonSourceView` over `frame[4 .. 4 + length)`, and places the Console input
cursor at `4 + length`. Failing either check emits the private
`MalformedRequest` tag `05`—a normal driver diagnostic, not an Epsilon
rejection, trap, or resource error.

## Observation

When the process exits 0, stdout contains the driver's returned rope:

| Tag | Result | Payload |
| --- | --- | --- |
| `00` | Exit | four-byte little-endian signed `i32` exit code, then exact stdout |
| `01` | Trap | one closed trap-kind byte, then exact stdout prefix |
| `02` | Reject | one closed rejection-reason byte, then four-byte source offset |
| `03` | Internal | four-byte source offset |
| `05` | MalformedRequest | none |

Every refusal below exits nonzero with empty stdout—no tag, no partial stdout,
and no Epsilon observation. Consistent with section 11, this profile has no step
limit; nonterminating programs diverge.

## Exact resource counters

The evaluator adds no internal budget; every runtime limit comes from the lower
chain running the receipt:

| Counter | Owner | Limit | Refusal | Witness |
| --- | --- | ---: | --- | --- |
| complete request | Gamma evaluator | 137,363,456 bytes | status 253, empty stdout | adjacent test in Gamma request-extent gates (the V4 16,777,217-byte run predates AlphaBootstrapV5) |
| sealed input | `ConformanceBytesV1` adapter | 4,194,304 bytes | status 253, empty stdout | exact and adjacent runs below |
| driver frame fields | private driver | `frame >= 4`, `length <= frame - 4` | tag `05` | exact and adjacent runs below |
| published observation | `ConformanceBytesV1` adapter | 4,194,304 bytes | status 254, empty stdout | adjacent test in [`tests/bootstrap/interpreted/delta/staged-compiler/run.sh`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/staged-compiler/run.sh) (`bytes_concat` doubling a 2,097,153-byte input) |
| cumulative immutable pairs | Gamma evaluator | 3,422,453,760 nodes | status 252, empty stdout | exact limit too slow for gate time; [`tests/bootstrap/proofs/heap-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/heap-boundary/README.md) crosses the retired V4 arena and the evaluator exhaustion test stays opt-in below |
| live call contexts | Gamma evaluator | 256 contexts | status 250, empty stdout | exact and adjacent runs below |
| temporary value stack | Gamma evaluator | 524,288 entries | status 250, empty stdout | dominated by the context cap here |
| lexical environment rows | Gamma evaluator | 131,072 rows | status 250, empty stdout | dominated by the context cap here |
| nested source lists | Gamma evaluator census | 255 levels | status 3 at census, before application mode | fixed property of the checked receipt |
| buffered output | Gamma evaluator | 135,266,304 bytes | status 254, empty stdout | unreachable: the adapter's smaller output cap triggers first |

Two adapter limits always bind before the Gamma evaluator's outer limits:

- The 4,194,304-byte sealed-input cap limits total accepted requests to
  `4 + 702,709 + 4,194,304 = 4,897,017` bytes, far below Gamma's 137,363,456
  bytes. Gamma's outer request limit only catches frames the adapter would
  already refuse, though it stays tested.
- The 4,194,304-byte output cap always triggers before Gamma's 135,266,304-byte
  output buffer fills.

Therefore, Epsilon inputs satisfy `source + stdin <=
4,194,300` bytes, and a published `Exit` result holds at most 4,194,299 stdout
bytes after its five-byte header.

## Storage account

Under [section 10](../LANGUAGE.md#10-resource-classification), this profile
tracks actual evaluator allocations rather than hypothetical dense memory. Every
Delta value—AST nodes, checked tables, runtime roots, snapshots, views, the
input cursor, and output ropes—lives in Gamma's append-only immutable pair
arena. Because Gamma never frees pairs, total demand is checking allocations
plus execution allocations.

Sparse runtime arrays preserve declared lengths without dense allocation:

- `epsilon_runtime_array_index_valid` checks the declared extent
  `E in 1..2147483647` on every access; unwritten indexes return typed zero
  without allocating.
- Indexed writes validate the path's extent, split points, and leaf, then
  rebuild only that path using immutable snapshots.
  `epsilon_runtime_array_insert` updates at most 31 midpoint splits and shares
  every untouched sibling. Contiguous empty siblings compress into a single
  checked interval around the occupied branch.
- Record field updates rebuild one path in an AVL tree keyed by checked field
  identity, copying O(log F) nodes for F stored fields.

These macOS arm64 timings used the earlier 721,484-byte diagnostic receipt:

| Workload | Observation | Time |
| --- | --- | ---: |
| `[i32; 2147483647]`, two writes and seven reads across the extent | `00` + exit 0 + stdout `A` | 1.43 s |
| `[i32; 2147483647]`, 5,001 scattered updates then `values[0] == 0` | `00` + exit 0 + stdout `B` | 151.25 s |
| `[i32; 4]`, 20,001 sequential updates then exact final cells | `00` + exit 0 + stdout `A` | 505.66 s |

The first run proves sparse storage because a dense `[i32; 2147483647]` cannot
fit in the pair arena. The other two confirm that bounds and value semantics
stay intact under repeated updates. Exhausting the pair arena exits with
`status 252` and empty stdout—the same boundary tested in
[`tests/bootstrap/proofs/heap-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/heap-boundary/README.md).
The opt-in test [`tests/bootstrap/interpreted/epsilon/pair-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/pair-boundary/README.md)
pairs a passing bounded loop with an unbounded write loop that hit the
40,265,319th pair on the canonical receipt (status 252, empty stdout/stderr,
4,250.673 s on macOS arm64), confirming the predicted failure mode.

## Refusal witnesses

These macOS arm64 timings also used the earlier 721,484-byte diagnostic receipt:

| Boundary | Exact (admitted) | Adjacent (refused) |
| --- | --- | --- |
| sealed input extent | `4,194,304`-byte frame: status 0, tagged `02` rejection of the empty declared source (the ~4.19M-byte stdin rope fits the arena) in 664.88 s | `4,194,305`-byte frame: status 253, empty stdout in 1.42 s |
| request extent | 137,363,456-byte request frame passes the extent check; the smaller adapter cap refuses first here | 137,363,457-byte request frame: status 253, empty stdout (from the Gamma profile; 16,777,216/16,777,217-byte runs were V4-era) |
| driver source-length field | declared length equal to remaining frame: `00` + exit 0 + `A` | declared length one past remaining frame: tag `05` |
| live call contexts | 34 nested non-tail machine calls: `00` + exit 34 + `A` | 35 nested calls: status 250, empty stdout, ~1.6 s |

Because each Epsilon call uses several Gamma contexts, the 256-context cap
allowed 34 nested calls and refused the 35th before producing output. This is a
receipt limit, not an Epsilon language cap, and may change if the receipt
changes.

Lower-chain refusals verified elsewhere rather than re-run on this receipt:
adapter output overflow (254) and program traps (249) are tested in
[`tests/bootstrap/interpreted/delta/staged-compiler/run.sh`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/staged-compiler/run.sh);
pair exhaustion (252) is tested in
[`tests/bootstrap/proofs/heap-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/heap-boundary/README.md)
and at the canonical evaluator edge in
[`tests/bootstrap/interpreted/epsilon/pair-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/pair-boundary/README.md);
statuses 1, 2, 3, 4, and 248 belong to
[`bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md`](../../gamma/interpreter/EVALUATOR_PROFILE.md);
and status 132 is Alpha's illegal-instruction trap, never an Epsilon result.

## What remains open

This document covers only the diagnostic profile: its counters, exact/adjacent
refusal tests, and guarantee that resource/transport refusals emit no Epsilon
output. The canonical entry lives in [`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md)
(EREQ v1 requests, canonical observations, EEOUT refusal frames, and mapping
every lower-chain refusal to outer `Incomplete` without needing an internal
budget layer). Two test suites exercise that canonical build:
[`tests/bootstrap/interpreted/epsilon/d-composition/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/d-composition/README.md)
checks and runs the full 569,920-byte, eight-file D closure—including
`OmegaScalarCompiler::compile` emitting the exact Alpha tape (8e63b21300)—and
[`tests/bootstrap/interpreted/epsilon/refinement/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/refinement/README.md)
checks byte-for-byte agreement with `RunEpsilon` over the D closure and member
mutations (fc23c46e4f). Only the standing conformance rule remains under
EPSILON-EVALUATOR: fix any checking or runtime bug that a D run or test exposes
(none is currently known).
