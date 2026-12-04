# Gamma body-height normalization

Start at [program.gamma](program.gamma). `normalize_program` runs between
[Gamma lowering](../lowering/README.md) and
[serialization](../emission/README.md), taking and returning the same
[Gamma program representation](../representation/README.md). It never parses
Delta, rechecks types, or writes output.

[expressions.gamma](expressions.gamma) manages height budgets and the shared
visit/resume loop. [arguments.gamma](arguments.gamma) and
[bindings.gamma](bindings.gamma) hold pending call and let children.
[helpers.gamma](helpers.gamma) extracts over-height fragments into new
definitions; [capture.gamma](capture.gamma) collects free bindings under
lexical scope.

The Gamma evaluator accepts at most 255 nested expression lists per function
body. Lowering can exceed 255 even when Delta source stays within its
1,024-level expression-depth limit. Normalization moves over-height fragments
into generated helper functions while keeping their exact evaluation position.

## Height budget

`normalization_height_limit` in [program.gamma](program.gamma) sets the
255-list budget. Each function body starts at 255. Any subtree whose recorded
height fits the remaining budget is reused unchanged; otherwise the loop
descends into its call or let children with budget minus 1.

Rebuilt nodes refresh both height and byte extent via the ordinary Gamma
constructors. Replacement helper calls compute their own extents. Free-binding
collection leaves the completed body and its summaries unchanged.

At budget 1, an over-height fragment reserves a helper name and restarts
normalization with a fresh budget of 255. Descendant helpers finish first.
Capture then collects free bindings from the finished, height-bounded body
(including arguments passed to descendant helpers) and appends the new
definition. The replacement call passes only already-bound atoms (height 0), so
the call has height 1. Lowering's shared wide-constructor projection helper
(height 3) already fits and is left untouched.

No computation moves into a sibling or before an enclosing initializer. The
helper call stays in the fragment's exact evaluation slot: branches stay
conditional, argument order and traps stay intact, and a tail-position fragment
becomes a tail call returning the fragment's result.

### Height and completion argument

[representation constructors](../representation/gamma/expressions.gamma) give
atoms height 0 and calls/lets `1 + max(child heights)`. The
[expression serializer](../emission/expressions.gamma) prints that exact
expression-list nesting (declaration and parameter wrappers sit outside the
body). Reuse keeps summaries intact, and capture does not alter the body.

Height addition cannot overflow for accepted profile-1 source (`N <= 4,194,304`
bytes). Any path has at most `N` authored expression starts. Lowering adds at
most 1 level for a call/let, `N` for a constructor product, 7 for arithmetic,
and `4 + 3*N` for a match (3 wrapper lets, up to `N` arm selectors plus their
comparison level, and up to `2*N` pattern lets and field projections). Each is
bounded by `16*N`, giving the loose bound `16*N*N <= 2^48`, well below signed
64-bit overflow. Shared projection prefixes do not add path height.

Order each visit lexicographically by `(height, 255 - budget)`. Descending to a
child lowers `height`; extracting at budget 1 keeps the same node but resets
budget to 255, lowering `255 - budget`. Finite argument lists and pending
frames cover the rest, so traversal terminates. By the same induction, every
returned body fits its budget: reused nodes fit, rebuilt children fit
`budget - 1`, and replacement calls have height 1. Each helper body finishes
normalization before its definition is appended, so the bound holds for all
generated helpers too.

This is a source-level proof, not a machine-checked certificate or a guarantee
that the evaluator has enough heap/time to finish every input. Byte-extent
arithmetic is proved separately.

## Captured bindings

[capture.gamma](capture.gamma) walks each finished fragment and builds three
counted lists: direct references, binders owned inside the fragment, and
argument batches from already-completed descendant helpers. It leaves the body
and binding atoms untouched. Global call heads and constants are never captured.

Unique binding IDs make one final set difference sufficient. Within a lowered
function, each ID belongs to one binder and every reference resolves to it, so
a free ID can never match an unrelated binder in a sibling or initializer.
Source IDs are declaration byte offsets; generated IDs are marker/coordinate
pairs. Same-named bindings in disjoint scopes have distinct IDs (for example,
`(let value Int (let value Int 1 value) value)` owns both IDs and captures
nothing). This relies on compiler-built plans, not synthetic trees that reuse
one ID across unrelated binders.

Capture modules:

- [capture/calls.gamma](capture/calls.gamma) walks ordinary call arguments.
  Only normalization creates marker-104 (`$h`) helper heads. Because
  descendants finish before parent capture, their replacement calls already
  hold sorted unique binding lists; collection keeps those counted lists
  directly without walking, sorting, or copying their elements.
- [capture/lets.gamma](capture/lets.gamma) records the binder and visits both
  children; ID subtraction replaces saved lexical scope spines.
- [capture/bindings.gamma](capture/bindings.gamma) orders generated bindings
  first by marker/coordinate, then source bindings by declaration offset, never
  inspecting pair addresses or source spellings.
- [capture/sets.gamma](capture/sets.gamma) sorts newly seen references and
  owned binders, unions sorted batches, and subtracts owned IDs. Merge and
  difference copy only consumed prefixes and share untouched tails. Merge sort
  uses logarithmic non-tail depth with tail-recursive element walks.
- [capture/result.gamma](capture/result.gamma) ties these steps together,
  returning the merged batch directly when there are no owned binders.

One sorted unique list supplies both helper parameters and replacement-call
arguments in the same order. Because every argument is an already-bound atom,
reordering moves no computation or trap; initializers stay where lowering
placed them, and pair values keep their identity.

Original spellings are also safe. Every free binding was active throughout the
fragment: Delta forbids shadowing active locals, so no internal binder can
clash with its spelling, and active captures have distinct spellings. Generated
`$` names use distinct markers and coordinates. Each Gamma function validates
independently, and capture never follows global helper calls. Only helper names
get fresh `$hN` IDs, assigned in extraction order while definitions append in
completion order (inner helpers may precede parents).

### Capture allocation ownership

Splitting descendants first avoids rebuilding oversized tails; reusing atoms
and bodies avoids renaming maps; batching skips re-walking completed helper
argument lists. None of these alone proves a linear whole-compiler bound.

Exact pair costs for the counted-list implementation:

- Starting a collection: 3 pairs; adding a direct reference: 3; adding an owned
  binder or completed batch: 4.
- Nonfinal ordinary argument continuation/payload: 3 pairs; let continuation: 2.
- Union emitting `q` entries: `2q + 1`; difference copying `p` survivors:
  `2p + 1` (unconsumed tails stay shared).
- Sorting `n >= 1` entries: at most `2.5*n*ceil(log2(n)) + 3*n - 2` pairs
  (`2.5*n` per recursion level for emitted entries, reversals, and splits, plus
  2 per internal node for split/join and 1 per leaf; an earlier note stated a
  `+1` linear term, but split prefixes and union joins make it `3*n - 2`, e.g.
  30 pairs for `n = 4` instead of 24). Existing helper batches are not
  re-sorted; an empty list still allocates 1 counted-result pair.

`capture_finish` prepends sorted direct references to the `k` completed helper
batches, merges the `k + 1` sorted lists pairwise via `capture_merge_all`, and
subtracts owned binders once. Each tail pass unions adjacent pairs, emitting
each entry occurrence at most once per pass over at most `ceil(log2(k + 1))`
passes. Because sorted-list union is associative and commutative, this produces
the exact same sorted batch and output bytes as the old left fold. With
`T = R + E` total entry occurrences across references and `k` batches, merging
and prepending allocate at most
`(2*T + 2)*ceil(log2(k + 1)) + 2*(k + 1) + 1` pairs. Sorting `O` owned binders
and subtracting once add at most `(2.5*ceil(log2(O)) + 3)*O + 2*T + 1` pairs.
This replaces the old left fold's `k*d` rescanning cost with a logarithmic
per-occurrence factor. Note `d` (with `d <= T`) is not capped by the 68,608 active-local
limit, because a fragment can own many disjoint internal binders before the
final difference removes them.

The program-wide aggregate uses the incidence bound from the
[emission audit](../emission/README.md#reachable-byte-count-bound). Collection
runs once per extraction (never on authored functions) over disjoint interiors:
`sum(R) <= 32*N`, owned binders satisfy `sum(O) <= G_binding <= 40*S + 15`
(byte literals add no binders), each helper batch feeds one parent (`sum(k) <= J`),
and `sum(E)` is bounded by the injective `(origin, ancestor cut)` charge
`C <= R*L <= 512*N*N`. Thus:

```text
sum(T) = sum(R) + sum(E) <= 32*N + 512*N*N
```

Summing across at most `J <= 64*N*N <= 2^50` collections (with
`ceil(log2(R)) <= 27`, `ceil(log2(G_binding)) <= 25`, and
`ceil(log2(J + 1)) <= 51`) yields:

```text
capture pairs <= 60,672*N*N + 5,680*N + 2,980*S + 1,118
                 + 128*(5*Decoded + 2*Literals)
```

Here `Decoded` is decoded literal bytes and `Literals` is literal count. Full
plan size `G <= 40*S + 15 + 5*Decoded + 2*Literals` can exceed `2^25`, so only
the binder-bearing bound enters the owned-binder sort term.

Each extraction root is an original plan occurrence; its helper restarts at
budget 255 and its replacement call fits budget 1, so it can never be extracted
twice. Thus `J <= G <= 47*N + 15 <= 64*N*N` (for `S <= N`, `Decoded <= N`,
`Literals <= N`), keeping 51 passes conservative. Literal trees have no
references or owned binders and only pay constant-degree traversal, empty
metadata, and empty-batch merges — conservatively charged at 128 pairs per
extra literal plan node so literal expansion stays explicit.

That coarse quadratic bound crosses the 3,422,447,206-pair arena at `N = 238`
because it ignores 254-level cut spacing, the 65,536 active-local cap, and the
syntax-ledger limit. The
[cumulative pair containment proof](../boundary/execution_storage.md#cumulative-pair-containment)
replaces it with Heavy-Light decomposition (`H <= 1,251` heavy edges plus
Jensen's inequality on `capture_merge_all`) and single-spend per-construct
accounting, proving every profile-1 compile uses at most 3,092,641,319 pairs
(90.36% of the 3,422,447,206-pair arena).

Checking and lowering pair costs are audited in
[checking](../checking/README.md#traversal-and-rebuild-pairs) and
[lowering](../lowering/README.md#traversal-and-rebuild-pairs), supplying
`G <= 40*S + 15 + 5*Decoded + 2*Literals` to this section's `45*G + 7*F + 1`.
Emission preflight allocates zero pairs, and publication traversal is bounded
in [emission](../emission/README.md#publication-traversal-pairs). Normalizer
frames and rebuilds are counted [below](#traversal-and-rebuild-pairs), and
lowering's lexical-trie inserts are counted in the
[name-trie audit](../checking/names/README.md#pair-accounting).

#### Full-width payload refusal

This stress test keeps the full-width control's declaration, pattern, and
entry, but makes `select` reconstruct `(Wide field00000 ... field65534)`
(1,704,033 bytes, SHA-256
`c69598944c34dc0f37187fb67bcf5624b021ac393a8cd8d91f7b967ab84a0945`). Expression
depth is 3, active locals are 65,536, and source and syntax fit their limits;
the expected result is exact payload refusal.

The old unbatched collector's nonfinal argument frame cost **five** pairs (2
frame + 3 payload), not 6. Just product cuts 2..257 used
`5 * sum(j=2..257, 65,535 - 254*j - 1) = 41,780,480` pairs — exceeding the
retired 40,265,318-pair arena (the current arena holds 3,422,447,206 pairs) —
and at least 183,609,879,296 binding comparisons.

With batching, product helpers prepend small field prefixes to shared suffix
batches, generated-first order joins payload bindings at the head, and pattern
helpers subtract their owned suffix once (copying the prefix once rather than
per binder). Lowering separately uses the exact-name trie instead of
2,147,450,880 linear comparisons.

Exact requested payload size derived directly from serialization:

| Component | Bytes |
| --- | ---: |
| Original unnormalized payload, including bound support members | 4,448,550 |
| 774 helper wrappers and decimal helper-name digits | 19,904 |
| 516 captures of the eight-byte payload binding | 12,384 |
| 16,909,062 captures of ten-byte field bindings | 473,453,736 |
| Total requested payload | 477,934,574 |

Three match-wrapper lets leave budget 252. Projection helpers have even IDs
0..514; binding-chain helpers have odd IDs 1..515 and capture prefixes of
length `251 + 254*j`. The final chain starts at field 65,529, leaving budget
249 for the constructor. Product helpers 516..773 capture suffixes starting at
`247 + 254*j`. Each family has 258 members (`j = 0..257`). Each nonempty helper
adds `16 + 2*name_length + 2*sum(binding_name_lengths) + 8*arity` bytes
(including LF), independent of capture order.

The [opt-in resource control](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/resource-boundary/README.md)
checks this source against the exact 40-byte DCOUT resource-12 frame:
coordinate and limit 16,777,212, requested 477,934,574.

Compiler SHA-256
`fbcb9e17b7ce0c75849136086bc5a4b6df4264054be72b5aae6d70325f9d0929` passed this
DCREQ/profile-1 test on macOS arm64 under an lldb halt breakpoint: status 2,
empty stderr, and the exact 40-byte frame (SHA-256
`c95d55ef5b5c741bad050d7b870bb66fa9989c44e8e4b5a1e15f6276e74d47d5`), using
36,033,367 cumulative pairs (89.5% of the retired 40,265,318-pair arena; see
[whole-producer study](../boundary/execution_storage.md#whole-producer-pair-study-measured)).
The instrumented run took ~30.5 hours on a heavily loaded host (a prior
uninstrumented run on the older closure took 4,855.704 seconds, before the
support-member manifest changed the expected frame).

### Static validation-environment bound

The Delta frontend allows at most 65,536 simultaneously active parameters, let
bindings, and pattern bindings. Lowering preserves scopes; only
[checked arithmetic](../lowering/arithmetic.gamma) (3 binders) and
[matches](../lowering/matches.gamma) (3 per payload match, 1 per nullary match)
add local binders. Products, calls, and field projections add none; pattern
lets match authored bindings. Because active wrappers sit along a single source
path of depth at most 1,024, an unnormalized body has at most
`65,536 + 3 * 1,024 = 68,608` active bindings.

Extraction preserves this cap: helper parameters replace a subset of already
active outer bindings rather than duplicating them, internal binders stay
scoped inside the helper, and nested extraction composes injectively (outer
collection reads an inner helper's argument batch, never its body). Sibling
scopes and let initializers never retain bindings from other children.

Gamma validates each function separately and resets its environment between
functions, so every authored or extracted body fits Gamma's 131,072-row
validation environment. This conservative audit does not bound runtime
non-tail call stacks; fixed runtime/adapter files and lowering's 2-parameter
projection helper fit independently.

## Traversal and rebuild pairs

Normalizer frames and rebuilt nodes are charged separately from capture. Each
plan node is visited at most twice and descended at most once:
`normalization_visit` returns fitting nodes immediately, otherwise descends
once; at budget 1 an over-height node restarts as an extraction root at budget
255 instead of descending at budget 1. Children are first visited under that
fresh budget, replacement calls (height 1) never descend, and rebuilt nodes are
never revisited. Every frame, cons, spine cell, and rebuild below therefore
occurs at most once per plan-node occurrence.

| Site | Pairs | Charged per |
| --- | ---: | --- |
| Kind-1 remaining-argument frame | 7 | argument edge of a descended call |
| Argument result cons | 1 | argument edge of a descended call |
| Rebuilt argument spine cell | 1 | argument edge of a descended call |
| `gamma_call` rebuild | 6 | descended call |
| Kind-2 pending-let frame | 4 | descended let |
| Kind-3 completed-initializer frame | 3 | descended let |
| `gamma_let` rebuild | 6 | descended let |
| Helper frame, generated name atom, two state records, helper definition, replacement call, helper cons | 22 | extraction |
| Authored definition rebuild, cons, and depth-zero resume pair | 6 | authored definition |
| Helper-list and definition-spine reversal | 1 | helper / authored definition |
| `gamma_program` root | 1 | program |

A descended call with `a` arguments allocates `9*a + 6` pairs, a descended let
allocates 13, and an atom allocates none. For `G` plan-node occurrences,
`J <= G` helpers, `F <= 32,768` authored functions, and `A`, `C`, and `L`
argument edges and descended call/let occurrences (`A + C + L <= 2*G`), the
machine allocates at most:

```text
9*A + 6*C + 13*L + 22*J + 6*F + J + F + 1 <= 45*G + 7*F + 1
```

This reduces normalizer machine pairs to lowering's plan size `G`; the capture
merge aggregate `T` is bounded separately under
[capture allocation ownership](#capture-allocation-ownership).

## Phase and receipt boundaries

`prepare_admitted_source` still returns the pre-normalization plan so the
lowering-height diagnostic can inspect raw heights above 255. Normal
compilation runs `normalize_program` before `emit_checked_program` writes
output. Fixed byte helpers and profile adapters stay unchanged.

When every authored body already fits 255, no helpers or rewrites occur and
output is byte-identical. Over-height programs simply gain ordinary Gamma
definitions in the same output program.

## Remaining resources

Generated helpers are ordinary Gamma declarations governed by the same
admission limits: profile 1's 16,777,212-byte payload cap stays under Gamma's
request limit and (at least 8 bytes per declaration) under its 2,097,152-row
function table; normalization enforces the 255-list body cap; and the
[static environment audit](#static-validation-environment-bound) keeps every
body under 68,608 bindings (inside Gamma's 131,072-row limit). Profile 2's
larger receipts must fit Gamma's function table separately. Non-tail calls and
heap allocation during a generated program's run belong to that program, not
the compiler. Normalization adds no new failure codes or profile limits.

The [normalization gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/normalization/README.md)
verifies body heights, capture behavior, evaluation/trap order, and generated
execution; the
[lowering-plan gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/lowering-plan/README.md)
keeps its pre-normalization checks. Satisfying the 255-list nesting cap does
not by itself close the full Delta bootstrap edge.
