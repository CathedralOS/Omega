# Epsilon evaluator entry: canonical request and observation envelope

This document specifies the canonical entry interface for the Epsilon evaluator
on the selected lower chain and records its resource, request, and observation
limits. It fulfills the EPSILON-EVALUATOR entry requirement: one explicit
profile, exact and off-by-one refusals, every lower-chain resource failure
mapped to section 10's outer `Incomplete`, and zero Epsilon output on any
resource or transport refusal. The development driver
(`tests/bootstrap/interpreted/omega-executable/execution_driver.delta`, documented
in [EVALUATOR_PROFILE.md](EVALUATOR_PROFILE.md)) is separate and for diagnostics
only.

Both entries wrap the same packed `epsilon_compiler.delta.sources` library whose
checking and runtime behavior the diagnostic profile measures. Only the outer
framing differs: the diagnostic driver uses private tags, while the canonical
entry enforces a versioned request header, artifact hash check, exact stdin
slice, canonical observation format, and an unmistakable refusal frame.

## Selected composition

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Gamma evaluator tape `gamma_evaluator_bytecode.tape` | 8,447 | `b2d35f99f8886985306dba1c5bc5309fb2c389b1c80b1fe79b79ed69f7042a0a` |
| packed Epsilon evaluator closure | 623,705 | `cc3cb7ad48a67d84befe2bb6b4cd3fc24135439498bd9584ef4d04ab4975113e` |
| canonical entry `interpreter.delta` | 6,359 | `7cb84514a07c3d2812e58342fe55dade828ac90619ac04c76bc3f2bea82414f1` |
| Delta support section | 4,301 | `439fef90e10007baec81920e84b89f50ad815a27af80499e4240e1dcd55f9243` |
| canonical evaluator receipt | 710,112 | `c9f6044dab7bafe38261ba2b7f9ed150df5957edc07647ba5acde330bc964051` |

The entry embeds the SHA-256 hash of the packed library. To build the Delta
input, concatenate the packed library and
[`bootstrap/epsilon/interpreter.delta`](../interpreter.delta) in order. Keeping
the entry beside the library directory ensures the hash covers only the library;
compiling that combined source with the Delta support section via the Delta
compiler (`DCREQ`, profile 1, `ConformanceBytesV1`) reproduces this exact
receipt. [The materializer](../../../tools/bootstrap/epsilon/evaluator_env.sh)
verifies the entry, library, and receipt hashes. The
[portable envelope profile](../../../tests/bootstrap/interpreted/epsilon/README.md)
tests wire-request refusals. Because the receipt begins with
`(def $application () Int 1)`, Gamma runs it in application mode.

## Request: EREQ v1

The entry takes one Gamma request whose sealed input is an EREQ envelope:

```text
0..4    little-endian u32 receipt length = 710,112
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

The entry validates fields in fixed order: length `>= 52`, identity bytes,
profile, clear high bits on lengths, closure hash, source length, stdin length,
and exact end of input. Any failure emits an EEOUT refusal frame without
invoking the evaluator.

## Publication classes

On exit status 0, stdout is the entry's returned rope. Its first byte selects
one of two disjoint formats that can never collide:

**Canonical observations** (the complete `RunEpsilon` result):

| Tag | Result | Payload |
| --- | --- | --- |
| `00` | Exit | four-byte little-endian `i32` exit code, then exact stdout |
| `01` | Trap | one closed trap-kind byte, then exact stdout prefix |
| `02` | Reject | one closed rejection-reason byte, then four-byte little-endian source coordinate |

**Refusal frames**, always 40 bytes starting with `FF 45 45 4F 55 54 01 00`
("EEOUT" version 1):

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

For outcome 1, `coordinate` is the offending request byte offset: header length
for `short_header`, first differing byte for `identity_or_reserved` and
`artifact_mismatch`, field offset for `unknown_profile`, `length_high_bit`, and
`section_extent`, and first extra byte for `trailing_input`. `section_extent`
also sets `limit` to the remaining bytes and `requested` to the declared length;
all other v1 frames zero `limit` and `requested`. For outcome 3, `coordinate` is
the evaluator's diagnostic source offset.

This layout mirrors the lower chain's `DCOUT` frame: its leading `FF` byte can
never match an observation tag, and no observation tag uses `FF`.

Internal evaluator bugs (`EpsilonEvaluatorSliceInternal`) emit EEOUT outcome 3,
never an Epsilon observation.

**Incomplete transport outcomes.** The evaluator cannot catch lower-chain limits:
the `ConformanceBytesV1` adapter rejects oversized sealed input or output
outside `main`, and context, stack, or pair exhaustion kills the process
immediately with empty stdout. A nonzero exit status with empty stdout therefore
maps to section 10's outer `Incomplete(resource, limit, requested, coordinate?)`
—never an Epsilon observation, EEOUT frame, or partial stdout:

| Status | Resource | Limit | Requested | Coordinate |
| ---: | --- | ---: | --- | --- |
| 250 | evaluator live call contexts | 256 contexts | 257 — the refused context | none |
| 252 | cumulative immutable pair nodes | 3,422,453,760 nodes | 3,422,453,761 — the refused node | none |
| 253 | sealed input bytes | 4,194,304 | the exact submitted sealed-input extent | none |
| 254 | published observation bytes | 4,194,304 | 4,194,305 — the refused byte | none |

For execution counters, the transport cannot report total program demand, so
`requested` records the first refused unit rather than a projected total. For
sealed input, `requested` is the submitted size known by the caller. Where one
exit status covers multiple counters, the resource table below identifies which
limit trips first in this build: the 256-context cap trips before the
524,288-entry value stack or 131,072 environment rows, and the adapter's
4,194,304-byte input/output caps trip before Gamma's larger buffers. A request
larger than 137,363,456 bytes fails before the adapter runs and maps to
`Incomplete(complete request, 137,363,456, submitted request extent)` under
status 253. Changing the evaluator or adapter requires re-checking which counter
binds first.

**Internal failure.** Any other process result maps to section 10's
`InternalFailure`: any other nonzero status (248 evaluator internal, 249 Delta
trap in the evaluator, 132 Alpha illegal instruction, or unknown codes), status
0 with empty stdout or an unknown tag byte, or a nonzero status with nonempty
stdout. None is an Epsilon result or EEOUT frame.

These four classes partition all possible process outcomes cleanly: canonical
observation, EEOUT refusal, `Incomplete`, or `InternalFailure`. No internal
budget layer or hypothetical dense-storage pass is added.

## Exact resource counters

The entry adds no internal budget; every runtime limit comes from the lower
chain running the canonical receipt:

| Counter | Owner | Limit | Refusal | Witness |
| --- | --- | ---: | --- | --- |
| complete request | Gamma evaluator | 137,363,456 bytes | `Incomplete` via status 253, empty stdout | adjacent test in [EVALUATOR_PROFILE.md](EVALUATOR_PROFILE.md) and `tests/bootstrap/proofs` boundary gates |
| sealed input | `ConformanceBytesV1` adapter | 4,194,304 bytes | `Incomplete` via status 253, empty stdout | exact and adjacent tests in [`tests/bootstrap/interpreted/epsilon/evaluator-entry/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/evaluator-entry/README.md) |
| EREQ envelope fields | canonical entry | fixed 52-byte header, declared sections, exact end | EEOUT outcome 1 | exact and adjacent tests in the same gate |
| published observation | `ConformanceBytesV1` adapter | 4,194,304 bytes | `Incomplete` via status 254, empty stdout | adjacent test in [`tests/bootstrap/interpreted/delta/staged-compiler/run.sh`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/staged-compiler/run.sh) |
| cumulative immutable pairs | Gamma evaluator | 3,422,453,760 nodes | `Incomplete` via status 252, empty stdout | exact limit too slow for gate time; [`tests/bootstrap/proofs/heap-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/heap-boundary/README.md) crosses the retired V4 arena and [`tests/bootstrap/interpreted/epsilon/pair-boundary/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/pair-boundary/README.md) keeps the refused test opt-in |
| live call contexts | Gamma evaluator | 256 contexts | `Incomplete` via status 250, empty stdout | exact and adjacent tests in entry gate: 34 nested calls pass, 35th fails |
| temporary value stack | Gamma evaluator | 524,288 entries | `Incomplete` via status 250, empty stdout | dominated by the context cap |
| lexical environment rows | Gamma evaluator | 131,072 rows | `Incomplete` via status 250, empty stdout | dominated by the context cap |

After the 52-byte EREQ header, `source + stdin <= 4,194,252` bytes fits inside
the 4,194,304-byte sealed input, and an `Exit` result carries up to 4,194,299
stdout bytes after its five-byte header.

## Storage account

Both entries share the same evaluator storage: every Delta value sits in Gamma's
append-only pair arena, sparse arrays keep declared extents without dense
allocation (`O(log E)` new nodes per write, sharing untouched siblings), and
bounds/value rules hold under cumulative allocation. The canonical entry adds
only header validation and one cursor into the sealed input starting at the
stdin offset. Opening stdin allocates the same fixed pair count whether stdin is
empty or full.

On Linux x86-64, a test program read two bytes from a 1 MiB stdin, printed the
first (`Q`), and exited with the second (`7`). The older native evaluator
(`b95769558667`) took 1.376 s and 181,156 KiB peak RSS; with the input cursor,
it took 0.129 s and 26,492 KiB peak RSS. Both returned `000700000051` (single
shared-host runs; only the evaluator hash differed).

The [pair-boundary test](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/pair-boundary/README.md)
drives pair allocation via repeated sparse-array writes. On macOS arm64, an
earlier run hit its 40,265,319th pair and exited 252 with empty stdout and
stderr in 4,250.673 seconds.

## Refusal witnesses

The [archived entry gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/evaluator-entry/README.md)
tests these boundaries. Its Console fixtures use the old `@` syntax; update them
to `&` to replay them now.

| Boundary | Exact (admitted) | Adjacent (refused) |
| --- | --- | --- |
| sealed input extent | 4,194,304-byte EREQ: passes adapter, then EEOUT `trailing_input` at 52 | 4,194,305-byte EREQ: `Incomplete` via status 253, empty stdout |
| EREQ header | 52-byte header, zero-section request: passes | 51-byte header: EEOUT `short_header` at coordinate = extent |
| identity | all 8 bytes exact: passes | each differing byte: EEOUT `identity_or_reserved` at its offset |
| profile | profile 1: passes | profiles 0, 2, 2^32-1: EEOUT `unknown_profile` at 8 |
| length high bit | high bits clear: passes | high bit set: EEOUT `length_high_bit` at 15 or 19 |
| closure identity | matching digest: passes | each differing byte: EEOUT `artifact_mismatch` at 20 + index |
| section extents | declared = remaining: passes | declared one past remaining: EEOUT `section_extent` at 12 or 16 |
| exact end | no trailing bytes: passes | one trailing byte: EEOUT `trailing_input` at first extra offset |
| live call contexts | 34 nested non-tail machine calls: `Exit` 34, stdout `A` | 35th nested call: `Incomplete` via status 250, empty stdout |

Every refusal above emits either an exact EEOUT frame or an `Incomplete` nonzero
exit with empty stdout—never a canonical observation.

## What remains open

This document completes the entry requirement: a section-11 envelope, resource
profile, deterministic refusal tests, lower-chain refusal mapping to outer
`Incomplete`, and zero Epsilon output on refusals. The envelope binds the exact
evaluator, source closure, stdin, profile, and `RunEpsilon` observation without
host parsing or policy for all constructs the evaluator supports. The following
earlier-revision test runs cover the remaining legs:
[`tests/bootstrap/interpreted/epsilon/d-composition/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/d-composition/README.md)
checks and runs the full 569,920-byte, eight-file D closure—including
`OmegaScalarCompiler::compile` emitting the exact Alpha tape and recording the
checking/execution allocation split (8e63b21300)—while
[`tests/bootstrap/interpreted/epsilon/refinement/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/refinement/README.md)
checks byte-for-byte agreement with `RunEpsilon` across all eight files and
mutations (fc23c46e4f). Only the standing conformance rule remains under
EPSILON-EVALUATOR: fix any checking or runtime bug that a D run or test exposes
(none is currently known).
