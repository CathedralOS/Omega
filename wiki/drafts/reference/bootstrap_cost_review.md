# Bootstrap cost investigation

Temporary evidence for P1 encoder feasibility and bounded Delta simplification
on [the bootstrap board](../../../TASKS_BOOTSTRAP.md). This is engineering
evidence — not an owner ruling, admitted artifact, or whole-chain proof. Both
comparisons are now decided, with each decision recorded above its measurements.
The Delta section stays to back mechanism retention notes and an inbound
`#delta-simplification` link; the P1 ledger tracks the paused consolidated
candidate until real full-subject runs replace its estimates or an owner ruling
retires the route. Delete this draft once both sections are absorbed or
superseded. The [minimization contract](../../../bootstrap/MINIMIZATION.md)
governs review rules.

## Delta simplification

Question: can we simplify Delta's normalization or name-cursor machinery without
breaking conformance across all admitted Delta inputs (not just Epsilon)?

**Decision — resolved: keep all three mechanisms unchanged.** Each serves an
active conformance requirement; removing any of them either shrinks the admitted
language or drops required data:

- **Body-height normalization stays.** Delta allows expression depth 1,024 while
  the Gamma evaluator allows at most 255 nested expression lists per function
  body, and lowering can exceed that cap; the
  [normalization gate](../../tests/delta/normalization/run.sh) tests depth 1,024
  and width 2,048. On Epsilon the pass already does minimal work:
  `normalization_visit` checks each root's recorded height against the budget
  and returns fitting nodes unchanged, costing one check and one rewrap across
  724 definitions, generating zero helpers, and leaving output bytes identical.
- **Both node summaries stay.** Cached byte extent drives emission's count-only
  preflight (producing the exact 16,777,212-byte limit check and DCOUT
  resource-12 refusal with the full count), while recorded height drives
  normalization's per-node check and the lowering-plan gate. Dropping either
  breaks a real consumer, not just internal metadata.
- **The shared-prefix name cursor stays as is**, matching its
  [owner README](../../../bootstrap/delta/compiler/implementation/checking/names/README.md);
  removing it saved nothing in conformance or failure behavior.

The exact-emission comparison is complete on Epsilon: with no over-height body,
normalization adds no helpers and keeps the receipt byte-identical. On
over-height sources, removing it breaks emission outright because the body
exceeds the evaluator's depth cap, so no further deletion test is needed.

Measurements used the 612,994-byte Epsilon-plus-entry input with SHA-256
`251a97366c26c4356e4c573e353f8998d3c7d26985bc6052deafc4fe28a43f94` (including
one separating LF; do not swap in an unseparated file). At
`59e73ffef81b550c0eac4946b0e40970dc90942b`, normalization left all 724
definitions at max Gamma height 69 with zero generated helpers. That does not
make normalization optional for deeper Delta sources, which the
[normalization gate](../../tests/delta/normalization/run.sh) and
[Gamma containment argument](../../../bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md#containment-argument)
require. Never drop metadata used by emission or narrow the language to fit one
program.

At `fe0b48924aebc7bd4818f1a75d870f98ba17e8b4`, disabling shared-prefix seek
reuse raised cumulative allocation from 2,242,373 to 2,517,725 pairs (+275,352
pairs at 40 bytes each — cumulative allocation, not live memory or host RSS),
with both runs emitting the exact 711,597-byte output within budget. Single-run
timings do not prove a speedup. Keeping the
[existing cursor](../../../bootstrap/delta/compiler/implementation/checking/names/README.md)
unexpanded leaves full parameter, constructor, and match limits open. Both runs
were on macOS arm64; Windows was not measured.

## P1 complete-route feasibility

The next unit and pause live in the
[complete encoder candidate](../../../tests/bootstrap/proofs/beta_encoding/ENCODER_CANDIDATE.md),
targeting the evaluator source and tape in
[the Gamma profile](../../../bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md).
The [complete encoding subject](../../../tests/bootstrap/proofs/beta_encoding/ACCEPTANCE.md)
requires total error-valued Beta definitions, independent source/tape/limit/theory
ownership, and an untrusted source-owned producer. An encoding proof still
leaves evaluator correctness trusted separately; shape, capacity, and partial
checks do not close P1.

**Decision — resolved.** The consolidated candidate's state layout supersedes
all earlier baselines. Retire these earlier routes completely:

- history-bearing scan state storing accumulated output and completed tokens
  (~10-20GB ground table, physically impossible);
- repeated output-successor counting (4,611,614 unshared / 2,122,796 shared work
  for that single component);
- the normalized linked-list recipe (8,553,056-byte record floor, already over
  the 8,388,608-byte request cap before theory and states);
- per-byte Word-successor source counting (25,285,216 request bytes; diagnostic
  only).

The consolidated candidate remains the active design, with two major levers:
use the allowed concat-collapse flatten (~10x on flatten) and evaluate moving
count out of state (~11.3x on distinct leaf states) before locking the state
record. Because no derived recipe fits the current limits, the pause holds.
Remaining paths — shrinking the recipe toward the ~675,017-work physical
ceiling, adding checked closed-lemma composition across bounded requests (needs
owner approval), or expanding native backing (owner ruling) — cannot be chosen
from this review alone.

The earlier measurements below used the 46,484-byte source and 8,355-byte tape
on macOS arm64 (no Windows runs or peak allocation measurements) and do not
estimate the full streaming encoder:

| Discriminator | Evidence and limitation |
| --- | --- |
| Per-byte Word-successor counting | At `e128a74dbba34b651ac7c36e782e66ec4a0c3eeb`: 25,285,216 request bytes and 11,204,359 shared work without running full-size or encoding. Not a valid baseline. |
| Exact source capacity | At `12090b9803e8c91732f94f18f8582874068cd2ca`: shape-mediated and direct counting checked at 547,817 and 641,773 work (1,718,316 and 1,999,560 request bytes). Neither checks ASCII or scanning. |
| Normalized identity state fold | At `06b76d3eb68963c4e4c8ed8903b686ebc921fc34`: 681,724 work; execution hit Incomplete at 655,361. A no-op byte step, neither an encoder nor a lower bound. |
| Connected literal components | At `802320b216f7dfa42cbe87ba44d3b1e47d3bd2e6`: history-bearing vs. factored local transitions checked at 24,489 vs. 27,673 work under the same theory. Local reuse did not make factoring cheaper; literal opcodes left dispatch, limits, and finalization unproved. |
| Normalized linked-list recipe | Floor of `184 * 46484 = 8,553,056` bytes already exceeds the 8-MiB request cap before theory and states. Rules out that recipe, not all proof evidence records. |
| Stateful binary-tree traversal | At `efe1898f290ac9b8220139f6331c7af74f57218f`: 42,081 Join/state keys and 7,096 right-source refs give `55*42081 + 4*7096 = 2,342,839` work (2,890,656 with shape capacity), still excluding byte steps, collection, ASCII, encoding, output, and finalization. |

Because that last trace kept completed tokens whereas the streaming encoder does
not, count the streaming encoder's actual states, fragments, compositions, and
sharing directly. Do not sum unrelated partial runs or extrapolate from tiny
literals, and do not promote scratch recipes or instrumented evaluators into
production tooling.

### Integrated ledger for the consolidated candidate

Measured on `d19361fe4deae73e1b488a940a872fec1ed885cb` (47,756-byte source,
8,575-byte tape; earlier runs used 46,484/8,355). Source census: 3,751 tokens
(595 distinct), 3,493 emitting tokens, 218 assertions, 19,495 comment bytes,
15,305 separator bytes, 76 distinct bytes, max token length 18 bytes, and 994
distinct pending-token prefixes. A mechanical binary split yields 47,747 Joins,
with 12,121-13,549 distinct subtrees under midpoint/power-of-two splits.

**What the candidate drops from incoming state.** Earlier designs stored the
accumulated output ByteList and completed-token history alongside the emitted
byte count. Dropping output history is mandatory: carrying an average 4,287-byte
output prefix (~103KB of Cons nodes) across ~95k distinct states needs a
~10-20GB ground table — 1,000x over the 8-MiB request cap before a single proof
row. Token history created 29,780 distinct transition keys vs. 1,685 local
(byte, comment, pending) keys. Keeping only comment mode, reversed pending
token, operand expectation, checked output count, and sticky failure stays small
on valid inputs (long malformed tokens affect only rejection paths).

**What it keeps and adds.** Keeping the checked output count in state keeps the
counter bill: the repeated output-successor recipe projects 4,611,614 unshared
work at 8,575 increments (4,494,082 on the earlier 8,355-byte tape) and
2,122,796 work with global DAG sharing — still 3.2x the work cap, with 95,136
proof rows, 69,538 ground terms, and 4,667,320 owner+witness bytes (~56% of the
8-MiB request cap for one component). The candidate also adds fragment sorts,
per-result fragments, Join composition, and a final flatten.

**Component ledger (work).** Measured where available, estimated otherwise; not
a full checked proof evidence.

| Component | Derived work | Basis |
| --- | ---: | --- |
| Theory formation, complete package | ~0.2-0.5M | Estimate (equations not yet written); current 57-function arithmetic package is 111,996 |
| Envelope/ASCII + source capacity | ~0.6M | Shape-mediated count checked at 547,817 on earlier subject; 76 byte classes share |
| Leaf byte transitions | ~0.4-0.9M count-free; ~4.5-9.5M with count in state | Census: 1,521 vs. 17,130 distinct leaf states; ~60-150/key + ~200-400 per shared transition |
| Join/state transitions | ~2.4-2.8M | 55+4/key over ~43-48k keys; count pushes keys toward 47,747 |
| Token completions | ~0.8-2.2M | 595 distinct tokens (~1-3k each) + ~3,751 uses |
| Output count | ~0.9-2.1M bounded add (unimplemented); 2,122,796-4,611,614 successor | ~3,494 distinct emission counts; 8,575 per-byte |
| Flatten | ~0.5-0.9M concat-collapsed; ~3-5M raw mirror | ~7k vs. ~95.5k fragment nodes + 8,575 appends (collapse allowed, not required) |
| Assertions, finalize, root | ~0.15-0.5M | 218 word-compare Equal + tape-length and owner-root checks |
| **Total** | **~6-9.5M optimistic; ~15-27M as written** | |

**Request bytes.** The shared counter alone takes 4,667,320 bytes. Adding
~17,130 state terms (~150-400B each), ~95-200k scan/flatten rows, subtrees,
token proofs, the full theory, and the owner tape lands around ~13-26MB —
1.6-3.1x the 8,388,608-byte request cap (and over the producer's 16,777,212-byte
output buffer at the high end).

**Storage.** The allocation formula allows `7,864,346 + 48W + 128` pairs for
work `W`. Under the 40,265,318-pair arena (1.75GiB), the physical ceiling is
W = 675,017, so the 655,360 work cap already uses ~97% of the arena. The counter
alone needs ~110M pairs (~4.4GB), and full totals need ~0.3-1.3G pairs
(~12-52GB). Raising the cap via a
"Larger work provision" therefore requires expanding native backing, not just
bumping a constant.

**Encoder-state sharing (measured).** Incoming state takes 17,130 distinct
values with count vs. 1,521 without — an 11.3x blowup from count alone (3,494
distinct counts at emission granularity, 8,575 per-byte). Interning cannot merge
states with different counts. Moving count out of state is the biggest lever
(~11x on distinct leaf states), shifting ~2M counting work into a separate pass
and raising how assertions discharge without count in state.

**Verdict on the named comparison.** Compared with the repeated output-successor
and history-bearing designs, the consolidated candidate turns an impossible
~10-20GB route into a bounded one (4,494,082 was only one unshared component).
Even so, every scenario exceeds the work cap by ~9-41x, the physical pair
ceiling by ~9-40x, request bytes by ~1.6-3.1x, and the pair arena by ~7-32x.
That gap is structural, not a tuning problem.

**Missing quantities (now measured).** We now have the full equation package and
an explicit producer replacing the estimates above. The theory is 116,992 bytes
(18 sorts, 361 constructors, 108 functions; encoder functions 58..108 take
22,816 bytes). A Python stepper (`tests/gamma/beta-encoding-theory/stepper.py`)
replays every ground call and emits unfold, congruence, and transitivity rows.
On the 47,756-byte midpoint-split evaluator source (22,339 interned owner terms)
and 8,575-byte tape, it rebuilt
`encode_Beta(S, 0x4000000, 0xfffffc) = Success(T)` in 24.1 seconds:

- owner proposition: 534,208 bytes (22,339 terms);
- proof evidence: 134,800,268 bytes across 2,130,039 witness terms and 3,182,484
  proof rows (1,018,573 unfold, 1,157,485 transitivity, 936,597 congruence,
  69,829 reflexivity; max depth 204);
- total request: 135,451,492 bytes (16.1x the 8,388,608-byte cap);
- projected checker work (not run, since the request is too large): at
  ~13.9-16.5 work/row across checked batches, ~45-52M work (~70-80x the 655,360
  cap and ~675,017 physical ceiling).

Producer peak RSS was ~2.8GB on macOS arm64. That reflects one straightforward
producer, not a hard lower bound — applying count-out-of-state, concat-collapse,
and tighter sharing would shrink it, but even a 10x cut leaves ~13.5MB and ~5M
work, still above every limit.

**Disposition.** Retire the repeated output-successor and history-bearing
designs; the consolidated candidate supersedes both. Measured at 16.1x request
bytes and ~70-80x work (reproduced at `6a1751fe08` on macOS arm64), a single
request cannot fit the current provisions. Three options remained: shrink the
3.18M-row / 2.13M-term proof evidence by ~100x toward ~675k work (unrealistic), add
checked closed-lemma composition across requests (needs owner escalation — plain
splitting does not work because the checker only resolves earlier rows in one
table), or expand native backing (owner decision). That choice is filed as owner
decision `beta-encoding-proof_evidence-admission`. Do not pick a larger profile
directly from these numbers.

## Coherent provisions

Evaluate the integrated recipe against the
[checker checking/allocation ledger](../../../tests/bootstrap/proofs/checker/CHECKING.md),
[comparison argument](../../../tests/bootstrap/proofs/checker/COMPARISON.md#amortized-allocation-argument),
and Gamma's frame and arena — not a work constant in isolation. Current limits
are 8 MiB and 655,360 work; larger private limits are candidates, not language
changes.

**Decision — superseded by owner decision `beta-encoding-proof_evidence-admission`,
which selects native backing; the provisions declined here now belong to
GAMMA-DERIVATION-CHECKER, and this section records why no smaller edit works.**
Every integrated scenario runs ~9-41x over the 655,360 work cap and ~1.6-3.1x
over 8 MiB, while the 40,265,318-pair arena physically tops out at 675,017 work
(~97% already used). Raising work therefore requires native backing (an owner
decision), and raising request size requires re-deriving ground, index, memo,
and allocation bounds. No partial ledger justifies choosing either.

Larger requests need re-derived bounds; larger Gamma frames need coherent memory
layouts and exact/adjacent failure checks; tighter allocation accounting must
cover accepted, rejected, and interrupted runs alike. If full costs justify more
native backing, compare a fixed zeroed startup allocation against
[static image constraints](../../../bootstrap/alpha/README.md) while keeping the
same monotone arena and auditing host realizations and out-of-memory paths. This
authorizes no new allocator, opcode, or accelerator.

Full resolution needs one complete ledger covering definitions, ownership,
request bytes, sharing, work, allocation, depth/time, and remaining uncertainty.
The ledger above quantifies the measurable bulk (~9-41x work over the ~675,017
ceiling, ~1.6-3.1x request bytes); remaining unknowns were the equations,
integrated recipe, and Join-level census. Keep the pause on isolated limit bumps
until full evidence exists; unrelated bootstrap work continues, and small proof
passes grant no new authority.
