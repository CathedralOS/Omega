# Expanded Gamma serialization

Start at [program.gamma](program.gamma). It prints the counted, ordered
definitions in a completed [Gamma plan](../representation/README.md), inserts
separators, and appends the selected profile adapter at the end.
[declarations.gamma](declarations.gamma) prints each definition's name,
parameters, and body. [expressions.gamma](expressions.gamma) prints calls and
lets; [atoms.gamma](atoms.gamma) prints atoms.

All static checks, profile validation, [lowering](../lowering/README.md), and
[normalization](../normalization/README.md) finish before any output byte is
written. A count-only pass then sums cached expression extents to measure the
full payload. Emission never classifies Delta constructs, resolves locals,
expands constructors or patterns, or builds arithmetic guards — those are
already explicit Gamma nodes.

## Atom and expression custody

Source atoms store exact source spans via retained-node accessors, so the
serializer copies those bytes directly without parsing Delta structure. Source
binding references reuse their binding atom; generated names keep their marker
and coordinate. Function atoms use the injective naming rule, and fixed words
and integers use dedicated text writers.

Expression printing uses explicit continuations for pending sibling arguments
and let initializers. Final arguments and let bodies tail-call with a scalar
pending-close count, so unary projection chains allocate no continuation frames.
This walk visits Gamma plan nodes, not Delta syntax nodes; counts govern list
projections, and continuation depth is unrelated to source depth or Gamma
expression-list height. Height summaries never alter printing or pick a
different layout.

## Fixed publication text

[text.gamma](text.gamma) handles low-level text output.
[support.gamma](support.gamma) binds the ordered members under
[`bootstrap/delta/compiler/support/`](../../support/README.md): the byte-rope
runtime, sealed-input support, and both `main` adapters live as ordinary Gamma
files and are copied verbatim from the sealed input's trailing support section.
The pipeline decides which members a profile emits and where, keeping runtime
selection out of expression printing while preserving definition order, spacing,
hygienic names, and the trailing LF.

Runtime text stays authored Gamma source under `support/`, not data baked into
the emitter. Request admission verifies the section's presence, and
`compile_admitted_source` checks every member's length and byte sum against the
bound table before running any Delta-source phase; a missing or corrupt member
fails atomically in DCOUT space 5 with no partial output. Count mode adds each
member's bound length; publication copies member bytes in order from sealed
input and adds the same length, allocating zero pairs. The
[staged compiler gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/staged-compiler/run.sh)
verifies exact member bytes, receipt lengths, and execution. Packed-word
printing stays separate.

Emission entrypoints take a count/publish flag and a running byte count.
Expression emission checks that flag once at entry; recursive printing never
rechecks it. Byte loops only write, and callers advance the count once per
written span. [extents.gamma](extents.gamma) computes the byte-size summary
stored on every Gamma node constructor, sharing atom spellings and call/let
prefixes with printing and summing cached child extents without unfolding
shared subtrees. Rebuilt nodes recompute their extent; reused nodes keep
theirs. Count mode sums span and packed-word lengths without reading or writing
bytes or building a rope. The coordinator adds the final LF to both totals. If
the total exceeds the profile's payload limit, it returns DCOUT `Incomplete`
resource 12 in payload space 2 with coordinate and limit equal to the cap and
the exact requested byte count, before writing a single byte. Publication
asserts its written total matches the preflight total; any mismatch is an
internal failure, not a resource refusal.

Preflight and node summaries use checked nonnegative addition, never
saturation. Negative metadata propagates the sentinel `-1` through every later
count operation. Before writing output, the coordinator converts `-1` into
`InternalFailure` code 2 (`emission_metadata_contradiction`), space 3, row 0,
limit/requested 0. Row 0 identifies the complete-program emission record, not a
corrupt child or source offset.

Positive signed overflow in private metadata still traps before any wrapped
count is accepted or written; the proof below shows profile-1 Delta source
cannot trigger it. Malformed projections and late replay mismatches stay raw
evaluator failures (a late mismatch cannot append a failure frame after bytes
were already written, so evaluator failure discards output). Serialization
summaries cost two extra immutable pairs per Gamma node (extent plus optional
unary-word prefix). Full Epsilon recompilation serves as the storage regression
check.

## Reachable byte-count bound

This source-level audit covers profile 1 (`3 <= N <= 4,194,304` source bytes;
every valid Delta program exceeds 3 bytes). It is not a machine-checked proof
or a memory/time guarantee. Counts below measure expanded expression
occurrences, not unique immutable pairs, so DAG sharing cannot hide a larger
printed tree.

The [lowering templates](../lowering/README.md) place each authored expression
child once: checked arithmetic binds operands instead of duplicating subtrees,
and match selectors keep each arm body once. An inline
[pattern projection spine](../lowering/matches/bindings.gamma) with `k` binders
prints at most a quadratic number of `first`/`second` calls (only widths up to
256 inline; wider patterns use linear calls to one shared height-3 helper). The
conservative quadratic bound below covers both forms. Pattern binders consume
distinct source tokens, so `sum(k) <= N` and `sum(k*k) <= N*N`. Allowing 128
occurrences per remaining source byte and `4*k*k` per pattern bounds total
original occurrences (including heads and binders) by
`M = 128*N + 4*N*N <= 64*N*N`.

Byte literals add at most `5*Decoded + 2*Literals` plan occurrences. Each
decoded byte maps to a distinct literal source byte and each literal owns two
quote bytes, costing at most 5 occurrences per literal source byte — well
inside the 128-per-byte allowance. Literal trees add no local references or
binders, so the reference and cut bounds below stay unchanged.

Local-reference occurrences are at most `R = 32*N`: arithmetic uses at most 11
generated references, match wrappers at most 2 per match, selectors 1 per arm,
each pattern initializer 1 payload reference regardless of chain length, and
authored references at most `N`. Any path has height at most `L = 16*N`: along
a path with `E` expressions, `F` constructor fields, `A` match arms, and `B`
pattern binders, `7*E + F + A + 2*B` covers constant wrappers plus variable
spines, and each count is at most `N`, fitting `16*N` (tighter than the height
audit's overflow bound).

Normalization moves subtrees into helpers without duplicating composite trees
into both caller and callee. Each extraction begins at a distinct original
call/let occurrence, so helper count `J <= M`. Charge each captured parameter
to one free local-reference occurrence inside its extracted subtree. Because
descendant helpers finish before their parent's capture, assign each
replacement-call argument an origin from one of that binding's references in
the extracted subtree. Outer capture can forward that origin across an ancestor
cut, deduplicating to at most one parameter per binding at that cut, so no two
captured bindings claim the same original reference. Thus
`(origin, ancestor cut)` injectively charges every capture, including forwarded
arguments. Replacement calls have height 1 and never trigger new cuts. Each
reference crosses at most `L` cuts, giving `C <= R*L <= 512*N*N`. This also
bounds the helper-name counter (`J <= 64*N*N <= 2^50`), keeping generated
names under 21 bytes.

Long identifiers need a weighted bound rather than `N` bytes per atom. Original
source-span spellings total at most `N` (each local reference reuses its
declaration's spelling, and its equal-length use also occupies source bytes).
At extraction cuts, a captured binding prints once as a helper parameter and
once as a call argument, adding at most `2*N*L` long-name bytes. Generously
charging fixed syntax gives the full payload bound:

```text
64*M + 128*J + 128*C + 2*N*L + N + 4,096 < 2^18 * N^2 <= 2^62
```

Here 64 bytes per original occurrence covers short spellings, annotations, and
punctuation; 128 bytes per helper covers definition and call framing; 128 bytes
per capture covers parameter and argument framing; and marker, bound support
members, and final LF total under 4,096 bytes.

Capture leaves normalized bodies and original atoms unchanged, and partially
normalized plans contain subsets of these helper/capture counts, so the bound
covers both intermediate cached extents and final payloads (not discarded
immutable copies). All partial sums are nonnegative and fit signed 64-bit math.
Profile-1 publication runs only after preflight accepts at most 16,777,212
bytes. For profile 2 (64 MiB source), this loose quadratic formula exceeds
signed 64-bit range and does not rule out overflow, though every extent
addition remains checked and oversized payloads still refuse before writing.
Serialization's own traversal pairs are bounded
[below](#publication-traversal-pairs).

### Unary fixed-word prefixes

[unary_words.gamma](unary_words.gamma) caches a compact prefix for one-argument
calls whose head is a fixed word of 1 to 7 bytes, without special-casing
primitives or inspecting source names. It packs the visible low bytes and their
length into one nonzero scalar below 2^59 (masking ignored high bytes). Zero
means no cached prefix, falling back to ordinary call printing.

The expression printer writes a cached prefix and tail-enters the single
argument with one more pending close, skipping atom and argument dispatch when
shared call nodes repeat in the output. Both paths share the same byte writer,
counts still come from canonical extents, and the final total must match
preflight. Rebuilt nodes refresh both summaries; nothing is keyed by pair
address, compiler ID, or source pattern.

No Delta lowering templates live here: calls, constructors, bindings,
arithmetic, and matches live under `lowering/`, and Gamma plan nodes live under
`representation/`.

### Publication traversal pairs

The only pairs allocated in this directory are pending-work frames in
[expressions.gamma](expressions.gamma): 4 pairs per nonfinal argument frame (2
frame cells + 2-pair counted payload) and 3 pairs per pending let-body frame
(2 + 1). Final children, unary-word calls, and pending-close counts allocate
none.

Count mode allocates zero pairs: expressions return cached extents and fixed
or atom spellings add measured lengths, so preflight never walks the plan.
Byte loops and definition/adapter writers use only `write` effects, locals, and
scalars. The two summary pairs per node belong to plan construction, not
traversal.

Publication runs only after preflight accepts at most `P` bytes including the
final LF (`16,777,212` for profile 1, `134,217,728` for profile 2). Charge each
frame to disjoint emitted bytes: a nonfinal argument owns its separator byte
and its own first emitted byte; a `let` owns at least 12 bytes after its
opening parenthesis (`let `, binder, ` `, `Int`, ` `, separator, `)`),
excluding the opening parenthesis since an enclosing argument can charge it.
Shared subtrees revisited per occurrence charge that occurrence's emitted
bytes. Hence:

```text
traversal pairs <= 4 * floor(P / 2) + 3 * floor(P / 12)
profile 1: at most 37,748,727 pairs
profile 2: at most 301,989,886 pairs
```

Serialization therefore cannot exhaust the pair arena on its own. This bounds
emission traversal only, not generated-program execution, and adds no DCOUT
codes or profile limits.

## Validation and remaining boundaries

The [emission gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/emission/README.md)
tests count/publication agreement, prefix caching and fallback, continuation
order, and capture preservation on private Gamma plans.

The staged gate compares exact receipts, runs generated programs, and tests
nested expressions and wide payloads. Epsilon checking and execution receipts
remain separate customer gates; any changed receipt must be explained rather
than silently updated.

The [lowering-plan gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/lowering-plan/README.md)
checks pre-normalization body heights. The normalizer enforces the
[selected Gamma profile](../../../../gamma/interpreter/EVALUATOR_PROFILE.md#exact-capacities)
limit of 255 nested expression lists per body; serialization never makes
extraction or capture choices.

Combined with earlier phases, whole-compiler profile-1 pair allocation stays
below the 3,422,447,206-pair arena by the
[execution-storage audit](../boundary/execution_storage.md#cumulative-pair-containment)
(`<= 3,092,641,319` pairs). Compiler-owned failure outcomes are limited to the
DCOUT tables, and generated-program admission bounds are proved by the payload
and normalization audits. Stack-safe traversal, complete-before-write planning,
and exact output preservation still do not close the full Delta bootstrap edge.
