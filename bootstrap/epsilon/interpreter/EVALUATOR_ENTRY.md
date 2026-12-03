# Epsilon evaluator entry: canonical request and observation envelope

This document defines the evaluator's realized entry boundary for the selected
lower chain and derives its explicit resource, request, and observation
profile. It satisfies the EPSILON-EVALUATOR entry obligation: one explicit
profile, exact and adjacent refusals, every lower-chain resource refusal
carried to the section-10 outer `Incomplete`, and no Epsilon observation on
any resource or transport refusal. The private diagnostic adapter
(`tests/bootstrap/interpreted/omega-executable/execution_driver.delta`, profiled
in [EVALUATOR_PROFILE.md](EVALUATOR_PROFILE.md)) is not this boundary; it
remains the development transport only.

The evaluator is unchanged: this document's edge wraps the same packed
`epsilon_compiler.delta.sources` closure whose checking and execution the
diagnostic profile records. What changes is the boundary. The diagnostic
adapter owns a private request frame and private observation tags; the
canonical entry owns a versioned request envelope, an artifact binding, an
exact stdin section, a canonical observation grammar, and a refusal frame that
no observation can produce.

## Selected composition

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Gamma evaluator tape `gamma_evaluator_bytecode.tape` | 8,447 | `b2d35f99f8886985306dba1c5bc5309fb2c389b1c80b1fe79b79ed69f7042a0a` |
| packed Epsilon evaluator closure | 622,547 | `ea40be3725182119158e0a8ecd72ff72dcba5aa42be2488cd6cb0503b7f55639` |
| canonical entry `interpreter.delta` | 6,359 | `0e4af9526a664766689283e7f3beaa1b720e5c760a0c328eaa5aeeed25ad096f` |
| Delta support section | 4,301 | `439fef90e10007baec81920e84b89f50ad815a27af80499e4240e1dcd55f9243` |
| canonical evaluator receipt | 709,282 | `f32f34b45b3feae12683bcbb54e2160eb1d22c07c70e159d0226468b9e65664d` |

The entry embeds the digest of the evaluator's ordered library sources. To build
the executable Delta subject, concatenate the packed library and
[`bootstrap/epsilon/interpreter.delta`](../interpreter.delta) in that order. The
entry sits beside the library directory so the digest covers exactly the library;
compiling that subject with the bound Delta support section through the bound
Delta compiler (`DCREQ`, profile 1, `ConformanceBytesV1`) reconstructs exactly
the canonical receipt. [The materializer](../../../tools/bootstrap/epsilon/evaluator_env.sh)
checks the entry, library and receipt identities. The [portable envelope
profile](../../../tests/bootstrap/interpreted/epsilon/README.md) checks the
entry's refusals on wire requests. The first declaration in the receipt is
`(def $application () Int 1)`, so the Gamma evaluator classifies it as an
application program.

## Request: EREQ v1

The edge consumes one Gamma evaluator request whose sealed input is the
complete EREQ envelope:

```text
0..4    little-endian u32 receipt length = 709,282
4..     exact canonical receipt bytes
...     sealed input = the EREQ v1 envelope:

 0..8    identity 45 45 52 45 51 01 00 00 ("EEREQ", version 1, reserved zero)
 8..12   evaluator profile, little-endian u32; version 1 assigns exactly 1
         (ExactConsoleV1: exact source closure, exact stdin, exact
         observation, no host parsing or policy)
12..16   source closure length, little-endian u32, high bit clear
16..20   sealed stdin length, little-endian u32, high bit clear
20..52   claimed evaluator-closure identity: SHA-256 of the packed
         epsilon_compiler.delta.sources closure this artifact was composed
         from, checked byte-for-byte against the bound identity embedded in
         the entry, so a request prepared for another artifact refuses on
         this artifact rather than evaluating the wrong boundary
52..     exact source closure bytes, then exact stdin bytes, then exact end
```

Validation order is fixed: extent `>= 52`, identity, profile, length high
bits, closure identity, source extent, stdin extent, exact end. A violation
publishes the EEOUT refusal frame below and never reaches the evaluator.

## Publication classes

A status-zero invocation publishes exactly the entry's returned rope, whose
first byte selects one of two disjoint classes — neither class is producible
by the other:

**Canonical observations** (the complete `RunEpsilon` observation):

| Tag | Result | Payload |
| --- | --- | --- |
| `00` | Exit | four-byte little-endian `i32` exit code, then exact stdout |
| `01` | Trap | one closed trap-kind byte, then exact stdout prefix |
| `02` | Reject | one closed rejection-reason byte, then four-byte little-endian source coordinate |

**Refusal frames**, always exactly 40 bytes, identity
`FF 45 45 4F 55 54 01 00` ("EEOUT" version 1) then:

```text
u8  outcome   (1 = request refusal, 3 = internal failure)
u8  space     (1 = request byte coordinate, 2 = internal diagnostic
               coordinate reported by the evaluator)
u16 reserved  (zero)
u32 code      (outcome 1: 1 short_header, 2 identity_or_reserved,
               3 unknown_profile, 4 length_high_bit, 5 artifact_mismatch,
               6 section_extent, 7 trailing_input;
               outcome 3: 1 evaluator_internal)
u64 coordinate, u64 limit, u64 requested, little-endian
```

`coordinate` is the offending request offset for outcome 1 — the header
extent for `short_header`, the first differing byte for
`identity_or_reserved` and `artifact_mismatch`, the field offset for
`unknown_profile`, `length_high_bit`, and `section_extent`, and the first
trailing byte for `trailing_input`. `section_extent` additionally reports
`limit` = bytes remaining for that section and `requested` = the declared
length; all other v1 frames carry zero `limit`/`requested`. For outcome 3,
`coordinate` is the evaluator's reported diagnostic source coordinate.

The layout mirrors the lower chain's `DCOUT` outcome frame so the family
stays machine-distinguishable: a refusal frame's `FF` lead cannot be an
observation tag, and no observation tag can be `FF`.

Internal contradictions — `EpsilonEvaluatorSliceInternal` — publish EEOUT
outcome 3, not an observation: a staging internal is not an Epsilon judgment.

**Incomplete transport outcomes.** The evaluator program cannot intercept a
lower-chain refusal: the generated `ConformanceBytesV1` adapter refuses an
oversized sealed input or output before or after `main` runs, and evaluator
context, stack, or pair exhaustion halts the process outright. These paths
therefore publish no bytes. At the edge boundary a nonzero status with empty
stdout is the section-10 outer `Incomplete(resource, limit, requested,
coordinate?)` — never an Epsilon observation, never an EEOUT frame, and never
a partial stdout. The status and the requester's own submitted extents carry
the fields:

| Status | Resource | Limit | Requested | Coordinate |
| ---: | --- | ---: | --- | --- |
| 250 | evaluator live call contexts | 256 contexts | 257 — the refused context | none |
| 252 | cumulative immutable pair nodes | 3,422,453,760 nodes | 3,422,453,761 — the refused node | none |
| 253 | sealed input bytes | 4,194,304 | the exact submitted sealed-input extent | none |
| 254 | published observation bytes | 4,194,304 | 4,194,305 — the refused byte | none |

For the execution-side counters the transport cannot carry the program's
complete demand, so `requested` reports the refused unit — the least demand
the bound refuses — not a projected total. The sealed-input refusal instead
reports the exact submitted extent, which the requester itself knows. One
status can back several counters; the dominated-counter derivations in the
resource table below name the resource that actually binds in this
composition. The 256-context bound trips before the 524,288-entry value stack
or the 131,072 environment rows, and the adapter's 4,194,304-byte input and
output bounds trip before the evaluator's own 16 MiB transport bounds — a
request beyond 137,363,456 bytes is refused before the adapter sees its input
and classifies as `Incomplete(complete request, 137,363,456, submitted request
extent)` under the same status 253. A changed evaluator or adapter
composition must re-derive which counter behind each status binds first; the
mapping above belongs to this exact receipt.

**Internal failure.** Every other process observation carries section 10's
`InternalFailure`: a nonzero status outside the four named above (248
evaluator internal, 249 authored trap in the evaluator's own Delta code, 132
Alpha VM illegal instruction, or an unassigned value), a status-zero
invocation with empty stdout or an unassigned lead byte, or a nonzero status
with nonempty stdout. None is an Epsilon judgment, a partial observation, or
an EEOUT frame.

The classification is complete and disjoint: every process observation of
this edge is exactly one of a canonical observation, an EEOUT refusal frame,
an `Incomplete` transport outcome, or `InternalFailure`. No evaluator-internal
budget is added — the envelope classifies every named refusal path, so the
fallback clause of the board item does not apply, and no hypothetical
dense-storage sizing pass is introduced.

## Exact resource counters

The entry owns no internal budget; every dynamic resource remains a counter
of the selected lower chain, now charged against the canonical receipt.

| Counter | Owner | Limit | Refusal | Witness |
| --- | --- | ---: | --- | --- |
| complete request | Gamma evaluator | 137,363,456 bytes | `Incomplete` via status 253, empty stdout | adjacent pinned by [EVALUATOR_PROFILE.md](EVALUATOR_PROFILE.md) and `tests/bootstrap/proofs` boundary gates |
| sealed input | `ConformanceBytesV1` adapter | 4,194,304 bytes | `Incomplete` via status 253, empty stdout | exact/adjacent executed in [`tests/bootstrap/interpreted/epsilon/evaluator-entry/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/evaluator-entry/README.md) |
| EREQ envelope fields | canonical entry | fixed 52-byte header, declared sections, exact end | EEOUT outcome 1 | exact/adjacent executed in the same gate |
| published observation | `ConformanceBytesV1` adapter | 4,194,304 bytes | `Incomplete` via status 254, empty stdout | adjacent pinned by [`tests/bootstrap/interpreted/delta/staged-compiler/run.sh`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/staged-compiler/run.sh) |
| cumulative immutable pairs | Gamma evaluator | 3,422,453,760 nodes | `Incomplete` via status 252, empty stdout | boundary no longer executable in gate time; [`tests/bootstrap/proofs/heap-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/heap-boundary/README.md) crosses the entire retired V4 arena and [`tests/bootstrap/interpreted/epsilon/pair-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/pair-boundary/README.md) retains the refused fixture for opt-in execution |
| live call contexts | Gamma evaluator | 256 contexts | `Incomplete` via status 250, empty stdout | exact/adjacent executed in the entry gate: 34 nested calls admitted, the 35th refused |
| temporary value stack | Gamma evaluator | 524,288 entries | `Incomplete` via status 250, empty stdout | dominated by the context bound |
| lexical environment rows | Gamma evaluator | 131,072 rows | `Incomplete` via status 250, empty stdout | dominated likewise |

Effective Epsilon-facing extents follow directly: `source + stdin <=
4,194,252` bytes inside one 4,194,304-byte sealed input after the 52-byte
header, and a published `Exit` observation carries at most 4,194,299 stdout
bytes after its five-byte tag/code header.

## Storage account

The canonical and diagnostic entries use the same evaluator storage: every Delta value is a node in the evaluator's
cumulative immutable pair arena, sparse runtime storage keeps declared extents
exact without dense allocation (`O(log E)` new nodes per indexed update,
sharing every untouched sibling), and declared bounds and value semantics stay
exact under cumulative per-update allocation. The canonical receipt adds only
the entry's fixed header checks and one cursor into the sealed input.
The cursor starts at the admitted stdin offset. Each read advances toward the
end of the request. Opening stdin costs the same number of pairs for an empty
stream and a full one.

In one Linux x86-64 run, a program read the first two bytes of a 1 MiB
stdin, wrote the first byte (`Q`) and exited with the second (`7`). The
native evaluator built from revision `b95769558667` took 1.376 seconds and
peaked at 181,156 KiB RSS. The native evaluator built with the cursor took
0.129 seconds and peaked at 26,492 KiB. Both returned `000700000051` for the
same program and input. Only the evaluator identity differed in the request.
These times cover one invocation on a shared host.

The [pair-boundary test](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/pair-boundary/README.md)
exercises cumulative allocation through repeated sparse-array writes. An
earlier macOS arm64 run reached its 40,265,319th pair during execution
and returned status 252 with empty stdout and stderr in 4,250.673 seconds.

## Refusal witnesses

The [archived entry gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/evaluator-entry/README.md)
records these request and execution boundaries. Its admitted Console programs
use the historical `@` spelling. Replay those programs with the current `&`
spelling to exercise the same execution boundaries.

| Boundary | Exact (admitted) | Adjacent (refused) |
| --- | --- | --- |
| sealed input extent | 4,194,304-byte EREQ: admitted past the adapter, then EEOUT `trailing_input` at 52 | 4,194,305-byte EREQ: `Incomplete` via status 253, empty stdout |
| EREQ header | 52-byte header, zero-section request: admitted | 51-byte header: EEOUT `short_header` at coordinate = extent |
| identity | all 8 bytes exact: admitted | each adjacent identity byte: EEOUT `identity_or_reserved` at its offset |
| profile | profile 1: admitted | profiles 0, 2, 2^32-1: EEOUT `unknown_profile` at 8 |
| length high bit | high bits clear: admitted | high bit set: EEOUT `length_high_bit` at 15 or 19 |
| closure identity | bound digest: admitted | each adjacent digest byte: EEOUT `artifact_mismatch` at 20 + index |
| section extents | declared = remaining: admitted | declared one beyond: EEOUT `section_extent` at 12 or 16 |
| exact end | no trailing bytes: admitted | one trailing byte: EEOUT `trailing_input` at first extra offset |
| live call contexts | 34 nested non-tail machine calls: `Exit` 34, stdout `A` | the 35th nested call: `Incomplete` via status 250, empty stdout |

Every refusal in the gate publishes either the exact EEOUT frame above or an
`Incomplete` transport outcome — a lower-chain nonzero status with empty
stdout; none publishes a canonical observation.

## What remains open

This document discharges the evaluator-entry leg: a realized section-11
envelope, its resource profile, deterministic refusal witnesses, the carry of
every lower-chain refusal to the outer `Incomplete`, and the rule that no
resource, transport, or request refusal publishes an Epsilon observation. The
envelope binds the exact evaluator artifact, the exact source closure, the
sealed stdin, this profile, and the complete
`RunEpsilon` observation without host parsing or policy, within the construct
coverage the evaluator currently implements. The last two legs are now
covered by these gates. The following measurements describe an earlier
compiler and evaluator composition.
[`tests/bootstrap/interpreted/epsilon/d-composition/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/d-composition/README.md)
checks and executes the whole 569,920-byte D closure — all eight manifested
members — through this canonical edge, including D's own
`OmegaScalarCompiler::compile` publishing the exact emitted Alpha tape, and
records the checking-versus-execution allocation split (8e63b21300), while
[`tests/bootstrap/interpreted/epsilon/refinement/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/refinement/README.md)
refines `RunEpsilon` over the exact D closure member sources: the
contract-derived model's observations agree with this edge byte-for-byte on
the same eight customers, with discriminating member mutations spanning
every member (fc23c46e4f). What remains under EPSILON-EVALUATOR is the
standing conformance clause: witnessed checking/runtime defects are
corrected when a D slice or contract control witnesses one, and none is
recorded.
