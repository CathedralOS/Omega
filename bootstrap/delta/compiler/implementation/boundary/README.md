# Delta request boundary

`request.gamma` implements the [selected admission contract](../../../LANGUAGE.md#compilation-requirements).
`outcome.gamma` defines the compiler failure value, phase-success wrapper, and
DCOUT V1 frame writer. `../../delta_compiler.gamma` validates the request
before invoking the pipeline. Request validation writes no output and never
inspects Delta source. Each phase returns either a success carrying the next
phase's input or the unchanged failure; failure output writes one 40-byte frame
and returns the Gamma application status `(pair tag 1)`.

Validation runs in strict order: complete 16-byte header, first wrong
magic/version/reserved byte, profile ID, declared source length limit, exact
body bytes, complete bound support section, and exact EOF. Profile 1 allows up
to 4 MiB of Delta source; profile 2 allows up to 64 MiB. An oversized declared
length returns `Incomplete` before reading body bytes. A truncated 16-byte
header reports its first missing byte even if an earlier header byte is wrong.

Past the request body, sealed input carries the bound support section — the
ordered members of [`../../support/support.gamma.sources`](../../support/support.gamma.sources).
A short body returns `malformed_request`; ending inside the support section
returns space-5 `incomplete_support_section` at EOF; any extra byte after the
sealed input returns `malformed_request` at that offset. Profile 1 accepts the
original three members or all four; profile 2 requires all four. The pipeline
verifies every present member's size and byte sum before reading Delta source.

Request-admission outcomes:

| Tag | Code | Meaning | Request coordinate | Limit/requested |
| --- | --- | --- | --- | --- |
| 1 Reject | 1 | malformed_request | first missing, incorrect, or trailing byte under the admission order | zero/zero |
| 1 Reject | 2 | unknown_profile | 8 | zero/zero |
| 2 Incomplete | 1 | source_bytes | 12 | selected source limit / exact declared u32 length |
| 1 Reject | 1 | incomplete_support_section | 5 bound support section: observed end of input | zero/zero |
| 1 Reject | 2 | member_mismatch | 5 bound support section: member's absolute sealed-input offset | zero/zero |

Request rows use coordinate space 4; support rows use space 5 (both are
absolute sealed-input offsets). `member_mismatch` fires during bound-table
verification before any Delta-source phase. Every 40-byte DCOUT frame contains
magic `ff 44 43 4f 55 54 01 00`, tag at byte 8 (matching exit status), space
at byte 9, two zero bytes, little-endian u32 code at byte 12, and little-endian
u64 coordinate, limit, and requested fields at bytes 16, 24, and 32, built from
embedded constants rather than a host table.

Frontend and entry-schema rejections (tag 1, limit/requested 0):

| Code | Meaning | Coordinate space | Coordinate |
| --- | --- | --- | --- |
| 3 | invalid_source_byte | 1 Delta source | first forbidden byte |
| 4 | invalid_syntax | 1 Delta source | malformed token/node, unexpected closing delimiter, or exact EOF |
| 5 | integer_literal_out_of_range | 1 Delta source | out-of-range decimal token start |
| 6 | duplicate_type | 1 Delta source | later type name |
| 7 | duplicate_constructor | 1 Delta source | later constructor name |
| 8 | duplicate_function | 1 Delta source | later function name |
| 9 | active_local_conflict | 1 Delta source | later parameter, `let`, or outer-conflicting pattern binder |
| 10 | duplicate_pattern | 1 Delta source | later binder repeated within one pattern |
| 11 | unknown_type | 1 Delta source | unresolved type-name token |
| 12 | unknown_constructor | 1 Delta source | unresolved constructor token |
| 13 | unknown_function | 1 Delta source | unresolved function-head token |
| 14 | unknown_local | 1 Delta source | unresolved local-value atom |
| 15 | type_mismatch | 1 Delta source | offending expression start, or wrong-owner pattern constructor token |
| 16 | arity_mismatch | 1 Delta source | application start, constructor atom, or pattern start |
| 17 | duplicate_match_case | 1 Delta source | later arm's constructor token |
| 18 | nonexhaustive_match | 1 Delta source | match-expression start |
| 19 | missing_entry | 0 none | zero |
| 20 | entry_schema_mismatch | 1 Delta source | present `main` declaration name |

Whole-source byte validation runs before lexing. Lexing skips comments and
accepts only parentheses, ASCII identifiers, single-byte arithmetic operators,
signed decimal integers, quoted ASCII characters, and byte strings. Decimals
validate full spelling before range (an overflowing prefix followed by a
nondigit is syntax code 4, not code 5); a bare `-` is an operator token.
Identifier scanning checks end and tail in one pass without consuming trailing
delimiters, anchoring malformed tails at token start; successful scans return
scalar ends rather than allocating per-token wrappers. Name-role checks reuse
that lexical pass to separate uppercase nominal names from lowercase/underscore
value names and reject reserved words (`Int` and `Bytes` are valid type
annotations, not nominal declarations; longer extensions are not reserved).

Balanced parsing finishes before grammar checking, so a stray or missing `)`
beats an earlier grammar error. Both use explicit counted worklists (no Gamma
call recursion proportional to nesting). Grammar checks declarations and
children in authored order, verifying required list shapes before child roles:
invalid children anchor at their start, missing children at the closing `)`,
and unfinished forms or functionless programs at EOF.

Grammar also tracks `parse_depth`: function bodies start at level 1, every
expression child (including atoms and match-arm bodies) adds 1, and
declarations, parameters, patterns, and arm wrappers add 0. Before checking a
level-1,025 expression, grammar returns tag 2 (`Incomplete`), code 8, space 1,
that node's start, limit 1,024, and requested 1,025. Balanced parsing and
earlier grammar errors take precedence. This compiler-profile limit is separate
from parenthesis nesting and evaluator stack limits.

The [syntax storage owner](../checking/syntax/README.md#syntax-storage) tracks
the cumulative syntax-arena budget (114,294,752 bytes in profile 1; 40 bytes
per Gamma pair) across parser nodes, spines, frames, the program root, and
grammar batches, excluding phase wrappers and later phases. Before an
allocation group exceeds the budget, it returns tag 2, code 7, space 1, the
owning construct's start (or EOF for the program spine), limit, and exact
requested bytes. Earlier request, byte, lexical, and reached parse/grammar
errors retain precedence.

Calls, constructors, arithmetic/Bytes forms, and constructor patterns keep
their argument/binder lists through grammar so arity, name, binder, and match
coverage errors stay semantic checks after global collection.

Global collection records every type, constructor, and function in authored
order without resolving types, so duplicates precede unknown declaration types.
Declaration resolution then visits declarations, constructors, and fields in
authored order: each function parameter checks name conflicts before its own
annotation, and parameters precede the result type (so an earlier unknown
annotation beats a later parameter conflict, while a conflicting parameter
beats its own annotation). All declarations finish before body checking, and
entry schema runs only after all bodies pass (empty source is invalid syntax,
not missing `main`; schema code 21 stays retired).

## Authored global-row provision

Global collection counts fresh authored declarations across three limits:

- `function_rows`: starts at 0, increments per fresh authored function
  (excluding metadata rebuilds, runtime helpers, and normalization helpers).
- `constructor_rows`: starts at 0, increments per fresh authored constructor
  globally across all data declarations (tags remain local per type; payload
  fields and metadata rebuilds do not count).
- `type_rows`: starts at 2 for `Int` and `Bytes`, increments per fresh nominal
  declaration (so 65,536 total allows 65,534 nominal types; builtins sit
  outside the nominal trie without raising the logical total).

| Tag | Resource code | Coordinate space | Coordinate | Limit/requested |
| --- | --- | --- | --- | --- |
| 2 Incomplete | 2 `type_rows` | 1 Delta source | fresh type-name token start | 65,536 / 65,537 |
| 2 Incomplete | 3 `constructor_rows` | 1 Delta source | fresh constructor-name token start | 65,536 / 65,537 |
| 2 Incomplete | 4 `function_rows` | 1 Delta source | fresh function-name token start | 32,768 / 32,769 |

In every namespace, exact duplicate lookup precedes the row limit: an
already-seen name rejects with code 6, 7, or 8 even at full capacity, while a
fresh over-limit name stops immediately with tag 2 before building metadata or
processing constructors (tag 2 code 4 is distinct from tag 1 syntax code 4).
Duplicate data names reject with code 6 before provisioning any constructors.
All byte, lexical, parse, and grammar/depth checks precede collection, and
declaration resolution follows it.

Collection uses independent immutable prefix cursors via
[`name-construction helpers`](../checking/names/README.md) (shared with
parameter cataloging) to cut discarded path copies while preserving authored
order and every limit above. Declaration resolution starts cursors from those
census roots, keeping nullary constructors intact and replacing only resolved
payload/function terminals while original census roots remain intact for
cross-checks.

In emitted Gamma, authored functions, runtime helpers, adapters, and extracted
helpers all occupy Gamma function rows. Every completed declaration takes at
least 8 bytes (`(`, `def`, `Int`, `)`), so profile 1's 16,777,212-byte payload
cap keeps emitted declarations at or below 2,097,151 — inside Gamma's
2,097,152-row table without a compiler refusal. Normalization separately proves
the 255-list body cap and 68,608-binding static environment cap
([normalization audit](../normalization/README.md#static-validation-environment-bound)).
Evaluator failures never substitute for compiler-owned refusals.

## Active local-row provision

[`../checking/environments.gamma`](../checking/environments.gamma) tracks the
immutable `(active-count, exact-name-trie)` local environment. Each function
starts at 0, increments per parameter, and extends once per `let` or pattern
binder.

At 65,536 active bindings, the next fresh name returns tag 2, code 5, space 1,
its source start, limit 65,536, and requested 65,537 before insertion. Semantic
checks precede this limit so they keep their own codes: parameters check
conflicts and own annotations first; `let` checks annotation, conflict, limit,
then initializer in the outer scope; patterns check outer conflicts and
within-pattern duplicates first. Continuations restore saved counts with saved
names across sibling scopes and match arms. Match coverage keeps its own
cursor and count. This limit tracks compiler local scopes, not Gamma's
environment table or physical runtime slots.

## Body traversal and coordinates

Body checking walks functions in authored order with explicit continuations and
immutable environments, returning the first failure unchanged:

- **Calls:** Resolve head, check each expected argument and its type in order,
  report missing arguments when reached, and report extra arguments only after
  all expected arguments pass (without checking extra argument bodies). Arity
  errors anchor at the call start (or constructor atom); type mismatches at the
  argument node.
- **`if`:** Check condition, true branch, then false branch. Non-`Int`
  condition anchors at the condition; branch mismatch at the false branch.
  Function return mismatch anchors at the body.
- **`let`:** Resolve annotation, check active-name conflict (opposite of
  parameters, which check conflict first), check initializer in the outer
  scope (mismatch anchors at the initializer), then check body in the extended
  scope.
- **`match`:** Check subject (nonnominal anchors at subject), then each arm in
  authored order: resolve constructor, check owner (anchors at constructor),
  payload arity (pattern start), duplicate case (constructor), binders (code 9
  for outer conflict, code 10 for in-pattern duplicate, both at later binder),
  arm body, and type agreement with earlier arms (arm body). Missing cases
  report code 18 at the match start only after all arms pass.

## Retained internal contradictions

Implemented internal-failure branches:

| Tag | Internal code | Meaning | Coordinate space | Coordinate | Limit/requested |
| --- | --- | --- | --- | --- | --- |
| 3 InternalFailure | 1 | retained_frontend_contradiction | 3 internal row | zero-based active typing-continuation row | zero/zero |
| 3 InternalFailure | 2 | emission_metadata_contradiction | 3 internal row | row 0, singleton complete-program emission record | zero/zero |

Code 1 fires on an unknown typing-continuation kind (when pair projections
succeed and depth > 0, using row `depth - 1`) or on nonpositive retained
argument counts in argument continuations (before type/arity checks). Negative
depths and nonpair frames stay raw Gamma failures; evaluator traps are never
caught into DCOUT. Code 2 fires when count-only emission sees a negative
retained extent (propagated as `-1`) before payload comparison or writing,
reporting row 0 for the program record. Positive signed overflow, malformed
projections, and late replay mismatches stay raw evaluator failures. Both codes
are exercised with synthetic retained structures in
[internal-boundary controls](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/internal-boundary/README.md).

## Remaining boundary work

### Resource ownership in the selected producer

Resource codes and limits are fixed across producers:

| Code | Resource | Selected limit |
| --- | --- | ---: |
| 1 | source bytes | 4,194,304 (profile 1), 67,108,864 (profile 2) |
| 2 | total type rows | 65,536 |
| 3 | constructor rows | 65,536 |
| 4 | authored function rows | 32,768 |
| 5 | active environment rows | 65,536 |
| 6 | coverage rows | 65,536 |
| 7 | syntax-arena bytes | 114,294,752 (profile 1), 1,073,741,824 (profile 2) |
| 8 | expression parse depth | 1,024 |
| 9 | live local slots | 65,535 |
| 10 | labels | 65,536 |
| 11 | fixups | 116,508 |
| 12 | payload bytes | 16,777,212 (profile 1), 134,217,728 (profile 2) |

Syntax budgets charge 40 bytes per pair (leaving 32 tail bytes in profile 1 and
24 in profile 2). These are compiler-profile limits, not Delta language rules.

| DCOUT resource | Selected producer ownership |
| --- | --- |
| 1 source bytes | Request admission, before reading the declared body. |
| 2–4 type, constructor, function rows | Authored global census, not generated Gamma functions. |
| 5 active environment rows | Scoped frontend bindings, not physical runtime slots. |
| 6 coverage rows | At most one distinct admitted constructor per match member; the global constructor bound makes an adjacent fresh same-owner member unreachable. Duplicate/owner checks still apply. |
| 7 syntax-arena bytes, 8 parse depth | Parser/grammar allocation ledger and expression-level worklist. |
| 9 live local slots, 10 labels, 11 fixups | Zero use in this producer; no physical slot allocator, label table, or fixup table exists. Preserve the identities and limits, without inventing allocations or adjacent refusals. |
| 12 payload bytes | Complete Gamma receipt, including runtime, adapter, separators, and final LF. |

Because this compiler emits Gamma source rather than Alpha machine code
([Gamma programs](../representation/gamma.gamma),
[lowering bindings](../lowering/bindings.gamma),
[normalization](../normalization/program.gamma),
[serialization](../emission/program.gamma)), it has no physical slot allocator,
label table, or fixup table — so resources 9–11 and internal code 3 are
unreachable rather than missing.

The profile-1 payload cap bounds generated function rows, and the
[normalization audit](../normalization/README.md#height-and-completion-argument)
proves the 255-list body cap and 68,608-binding static environment cap (inside
Gamma's 131,072-row limit). Runtime stacks, heap, and I/O of generated programs
remain runtime limits, not compiler outcomes.

The [execution-storage audit](execution_storage.md) bounds the compiler's own
call contexts, lexical rows, temporaries, and profile-1 (`ConformanceBytesV1`)
cumulative pair allocation below the 3,422,447,206-pair arena (at most
3,092,641,319 pairs, 90.36%, 329,805,887 pairs headroom; profile 2
`ConstructionBytesV1` is not universally contained in the 128 GiB Beta
evaluator). Supporting per-phase audits live in
[emission](../emission/README.md#publication-traversal-pairs),
[normalization](../normalization/README.md#traversal-and-rebuild-pairs),
[checking](../checking/README.md#traversal-and-rebuild-pairs), and
[lowering](../lowering/README.md#traversal-and-rebuild-pairs) (bounding plan
size `G <= 40*S + 15 + 5*Decoded + 2*Literals`, where `Decoded` is decoded
literal bytes and `Literals` is literal count). The
[cumulative pair containment proof](execution_storage.md#cumulative-pair-containment)
combines `B_syn = 2,857,368`, source-byte disjointness
(`12*N_names + 70*N_lit <= 70*N`), Heavy-Light decomposition (`H <= 1,251`
heavy edges with Jensen's inequality), and per-construct single-spend
accounting, verified by
[`tests/bootstrap/interpreted/delta/containment.py`](../../../../../tests/bootstrap/interpreted/delta/containment.py).
Under the retired 40,265,318-pair arena, the
[measured whole-producer study](execution_storage.md#whole-producer-pair-study-measured)
combined arithmetic nodes (240 pairs each) with identifier bytes (3 pairs each)
to hit raw halt 252 on a 4,194,288-byte source; under the current
3,422,447,206-pair arena that corner finishes cleanly with `DCOUT Incomplete`
resource 12.

### Arithmetic allocation probe

At `8148975c62` on macOS arm64, a stress family used `n` nullary `Int`
functions `tree0`..`tree(n-1)`, each starting from `1` and repeating
`tree = (+ tree tree)` eight times (height 21), with `main : Bytes -> Bytes`
returning its input if `(tree0)` equals 256.

At 64 trees, the 99,395-byte source
(`3273c285a1e566744be97d57b0a18cce8df0b2e48039659f80c2cad467000e2c`) compiled
under DCREQ profile 1 in 179.839s to a 3,372,065-byte receipt
(`257ae0f993cefc348dcf8a5d239123763e99783b4334b3b52b60b9e3fd94bb94`) that ran
with status 0 and output `00 41 80 ff`. At 512 trees, the 795,103-byte source
(`0b9b7e2ebb16bfdf2958d3791e9e140aa72facfab2a2852b344f360a2509847d`) returned
DCOUT `Incomplete` in 159.220s: syntax resource 7, coordinate 735,359, limit
114,294,752, requested 114,294,880.

Parser and grammar use `40 * (5,658*n + 140)` bytes, so 504 trees fit and 505
refuse at resource 7 (lowering uses 50,504 pairs per tree; at 504 trees syntax,
lowering, and arithmetic typing total 30,876,188 pairs — below even the retired
40,265,318-pair arena and well inside the current 3,422,447,206-pair arena).
The [whole-producer pair study](execution_storage.md#whole-producer-pair-study-measured)
covers the full-compiler allocation picture instead.

### Wide-constructor allocation probe

A width-focused stress source had one `data W` constructor with 65,000 `Int`
fields, seven functions matching all 65,000 fields, one 10,000-parameter
function, and a `Bytes -> Bytes` `main` (3,837,573 bytes, SHA-256
`acbf6908b5cac63c7dc6ba2852f125a7cbd2f8c3aba6eb4a3b8094ed4cb0c7e4`), staying
inside all row, request, and 1,024-depth limits.

Under profile 1 on macOS arm64 (using the closure pinned in
`tests/bootstrap/interpreted/delta/resource-boundary/compiler.tsv`), it failed
in 650.7s with status 2, empty stderr, and DCOUT `Incomplete` resource 7,
coordinate 76,595 (the 19,147th field-type atom, where grammar's pending batch
crossed the arena by 8 bytes), limit 114,294,752, requested 114,294,760. Later
phases never ran.

### Post-frontend allocation stress frontier

Every measured profile-1 stress family hits an existing resource limit before
stressing post-frontend allocation: arithmetic and wide-constructor probes hit
resource 7 (coordinates 735,359 and 76,595), and full-width reconstruction hits
resource 12. Profile-1 post-frontend pair allocation is bounded universally by
the [execution-storage audit](execution_storage.md#cumulative-pair-containment)
(`<= 3,092,641,319 < 3,422,447,206` pairs) and tested by
[`tests/bootstrap/interpreted/delta/containment.py`](../../../../../tests/bootstrap/interpreted/delta/containment.py);
stressing post-frontend allocation would require a profile-2 family outside
that bound.

### Producer invariants rather than arbitrary corruption coverage

Owner and body-start assertions in
[`checking/types.gamma`](../checking/types.gamma) compare fields built directly
from the same node by
[`catalog_function_signature`](../checking/declarations/functions.gamma). We do
not turn every internal assertion into a synthetic DCOUT code without a
reachable producer/consumer disagreement. Similarly, the
[emission occurrence argument](../emission/README.md#reachable-byte-count-bound)
bounds profile-1 byte counts below `2^62`; profile 2 lies outside that proof.

### Publication and generated admission

After normalization, count-only preflight sums the full Gamma payload
(including bound support members, separators, and final LF) without writing.
Exceeding the limit returns tag 2, resource 12, payload space 2, coordinate and
limit equal to the cap, and the exact requested byte count.

All DCOUT tables are embedded; both profiles share request-failure codes.
Resources 9–11 and internal code 3 are unreachable by construction, while
internal codes 1 and 2 are tested by the
[internal-boundary gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/delta/internal-boundary/README.md).
Lowering builds a complete height-annotated Gamma plan, normalization trims
bodies to 255 lists without adding refusal codes, and the
[execution-storage audit](execution_storage.md#cumulative-pair-containment)
closes profile-1 pair containment (`<= 3,092,641,319 < 3,422,447,206` pairs;
profile 2's 64 MiB / 1 GiB limits remain outside the 128 GiB Beta evaluator's
pair bound). Runners must never fabricate DCOUT frames from empty-stdout
evaluator exit codes. Generated ConformanceBytesV1 programs own their own
runtime statuses, and successful compilation outputs unwrapped Gamma source
ending with the entry-written final LF.
