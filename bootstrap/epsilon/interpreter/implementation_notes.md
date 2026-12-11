# Epsilon evaluator implementation notes

See [the source guide](README.md) for the entry point, phase layout, and file
manifest. These notes cover implemented semantics, diagnostic rules, validation,
and remaining work.

This Delta-written evaluator checks and runs Epsilon programs:

```text
Gamma evaluator + Delta-written Epsilon evaluator + exact Epsilon source
  -> Epsilon execution
```

The implementation covers all rejection/outcome types, full lexing, native AST
values, an allocation-free token scanner, full type/expression/transition/body/
declaration parsing, scoped name collection, structural type formation, the
resolution catalog, ordered local resolution, scalar/aggregate value-place
tracking, and deterministic body-error selection. Lexing validates every source
byte before scanning tokens and literals, returning the exact reason and packed
offset with no host-generated token list. AST nodes are recursive Delta values
with exact source spans rather than byte ropes or numeric arena IDs. The scanner
rescans one token at a time after lexing succeeds and returns start, code, end,
and literal value as immediate `Int` values: lookahead repeats bounded work
instead of allocating transient token objects in the immutable heap. The parser
still accepts the retired arm-level `return expression?` with scalar lookahead
for `pattern ->`. Under the ratified
[expression-arm contract](../LANGUAGE.md#8-machines-states-and-transitions),
arms return expression values directly and forward call results; migrating the
parser, checker, executor, and reference model is tracked under **OMEGA-D** in
[TASKS_BOOTSTRAP.md](../../../TASKS_BOOTSTRAP.md). Parse results wrap only the
AST node with no extra cursor or span copies. This library defines no `main`;
[`bootstrap/epsilon/interpreter.delta`](../interpreter.delta) appends `main` to
the packed library. Its receipt, EREQ request format, canonical observations,
and EEOUT refusal frames are specified in [`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md)
and tested by `tests/bootstrap/interpreted/epsilon/evaluator-entry/run.sh`.
Execution starts at `Main::main` after checking succeeds; the conformance checks
below still apply.

Local, machine-parameter, state-parameter, and transition-payload bindings keep
their checked declaration identities while runtime roots separate invocations.
Ordinary values are immutable scalar, record, array, or sum snapshots; views
store a backing descriptor and range. Places store a root ID, field/index path,
and leaf storage type. Field paths use checked owner and member identities
rather than strings or spans, so sibling fields of the same type and distinct
array elements stay separate.

Record and array snapshots share immutable sparse children; unwritten cells
return typed zeros without allocating full trees. Records store checked field
identities. Arrays store their length and an immutable sparse interval tree over
indexes: an empty tree returns typed zero, a leaf holds one index/value, a
branch splits at the midpoint, and a compressed window spans a branch whose
intervening siblings are empty. Reads and writes verify that every visited
window is a strict midpoint descendant and owns its branch even when the target
index is outside the window, rebuilding only the updated path and sharing all
other branches. At most 31 splits cover any positive `i32` length. Parent
reconstruction uses its own stack, separate from array or record child trees.
Assignment replaces the target subtree; copying or returning aggregates never
aliases the source root. Root IDs increase monotonically: call return drops
callee roots without reusing IDs or touching caller roots. State transfer drops
old block locals while keeping roots referenced by view arguments, machine
parameters, or `self`, and later transfers re-check liveness so expired views do
not pin storage forever. This is a staging storage layout, not a final physical
storage profile.

Grouped/local reads and `assert` share the scalar evaluator used by
`Console.write_byte` and `Console.exit_process`. Argument arithmetic or bounds
traps fire before output, byte-range checks, or exit, keeping all prior stdout
on exit, arithmetic, shift, `ByteRange`, and `Assertion` traps. All scalar
operators—including short-circuit Booleans, bitwise ops, shifts, division, and
remainder—are implemented. Byte reads zero-extend to `i32`; byte writes trap as
`ByteRange` outside `0..255` without mutating storage. Assignments resolve the
full left-hand place before evaluating the right-hand side; indexed writes check
bounds before running the right-hand side, then write into the post-RHS store.
Indexed reads of places read from the post-index store, while projections of
ordinary values read from their captured snapshots.

Views store their underlying backing and element range, never another view
variable. String literals decode the closed escape set into immutable bytes.
The decoder merges equal-sized adjacent chunks as each byte arrives. The
finished value preserves source order and has logarithmic indexing depth,
including for a subview of an embedded deployment scanned against sealed stdin.
`.as_slice` borrows the array place over its full range without copying; slicing
a non-place array shares its immutable snapshot. Subviews compose offsets
against the same backing. Slicing evaluates base, low, and high in order before
checking bounds (defaulting to 0 and length). Indexing a place-backed view reads
from the post-index store. View elements and local views never expose an
assignable place.

All four Console calls execute. `read_byte` advances one sealed input cursor
shared across calls and states, returning `0..255` as `i32` or `-1` at EOF; root
allocation and cleanup preserve that cursor. `write_line` evaluates its view
argument before emitting bytes plus LF, preserving prior output if evaluation
traps. `write_byte` and `exit_process` keep the same effect order. The
diagnostic driver reads a private source-length/source/stdin frame, slicing the
source window in place and reading stdin from the remaining bytes while keeping
source-relative offsets. That diagnostic transport uses private result tags:
exit carries signed `i32` and stdout, trap carries trap kind and stdout prefix,
reject carries reason and source offset, internal errors and malformed inputs
use separate tags, and retired tag 4 stays unused (preventing exit-code
truncation mod 256 or lost diagnostics). See the
[execution gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/interpreted-omega-experiment/README.md#private-execution-observations)
for byte layout; outer Gamma failures never convert into these tags.

One invocation loop runs statements and blocks for both entry and states,
retaining locals, storage, and output up to the terminal. Scalar transitions use
checked subject and pattern tables, executing only the matched arm and trapping
as `NonExhaustiveTransition` if none matches. State transfers evaluate arguments
left to right against old bindings, drop dead block roots, bind new state
parameters, preserve machine parameters and receiver, and tail-call the target
state. Resultless return, falloff, and Console write/exit continuations end the
invocation without touching other states.

Machine calls dispatch by checked callable ID. Receiver calls resolve the full
receiver place before evaluating arguments left to right; each argument captures
its value before the next runs, and callee parameters/locals get fresh roots.
Nested receiver calls mutate the live receiver place directly instead of
copy-in/copy-out. Both free and receiver machines support recursion, value
returns, resultless returns/falloff, and exit/trap propagation. Returning drops
callee roots and returns a non-place value while keeping caller storage updates.
Expression evaluation threads storage and stdout through operators, arguments,
indexes, assignments, returns, and transition subjects. Only the outer entry
wrapper turns normal completion into process exit; recursive `self.main()` keeps
its receiver.

Sum constructors run through `execution/sums/construction.delta` using checked
owner/case IDs (never receiver lookup), evaluating arguments left to right and
capturing immutable payload snapshots. `sums/defaults.delta` builds lazy
first-case zero sums when the checked owner is known. Concrete sums store exact
owner/case IDs and independent payloads. `sums/transitions.delta` evaluates the
subject once and picks the first matching case or wildcard (missing sum coverage
at runtime is an internal error, not a scalar trap). `sums/bindings.delta` binds
fresh arm-local payload copies keyed by pattern and binder ID: mutating a binder
does not mutate the subject, and a view taken from a binder array keeps that
backing across state transfers via normal root liveness.

Constructor arguments write each payload field immediately under the
[constructor payload establishment rule](../LANGUAGE.md#epsilon-constructor-payload-establishment-order):
an out-of-range `u8` payload traps as `ByteRange` immediately, keeping earlier
effects and skipping later arguments, while valid aggregates capture immutable
snapshots before later arguments run.

Impossible checked states fail as internal errors rather than `Unsupported`:
non-call control targets, missing field refs, views stored as aggregates, or
logical operators passed to the non-logical scalar helper. Offsets point to the
normalized core, full projection, or type start (or 0 in the pure scalar
helper), with no buffered stdout emitted. No `Unsupported` branch remains in
execution.

All grammar constructs parse and have staging execution paths—including
boundary/data/machine declarations, receiver-only qualified machines, states,
nonempty EOF checks, ordinary `self` bindings, disjoint constructor/method
lookup, unqualified/receiver/boundary calls, explicit state transfers,
state/machine collision errors, four-stage transition-pattern checks, final
wildcards, bare-state checks, resultless-argument anchors, five local block-exit
effects, post-`never` checks, `.as_slice`, and `array.as_slice()` rejection.
Staging execution alone does not prove full spec conformance: the canonical
entry in [`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md), full eight-file Omega D
execution in
[`tests/bootstrap/interpreted/epsilon/d-composition/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/d-composition/README.md)
(including `OmegaScalarCompiler::compile` emitting the Alpha tape), and
spec-model comparison in
[`tests/bootstrap/interpreted/epsilon/refinement/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/refinement/README.md)
exercise current coverage, while resource containment beyond the lower-chain
profile remains open. New work must cite a concrete failing program or spec
requirement. Entry diagnostics and structural type formation are implemented;
the [resource contract](../LANGUAGE.md#10-resource-classification) requires
accounting for actual cumulative Gamma allocation rather than a hypothetical
dense-storage pass. The standing conformance clause in `EVALUATOR_ENTRY.md`
still applies to any witnessed bug.

The [closure-checking contract](../LANGUAGE.md#4-names-types-and-closure-checking)
governs namespaces, locals, transition binders, and same-phase
`InvalidBoundary`/`DuplicateName` ordering. The name census collects all type
owners and qualified machine IDs first, then checks member, parameter, state,
let, and transition-binder scopes by exact bytes, returning the earliest
declaration-start error. Member, payload, declaration, local, and state folds
all keep the earliest error in a tail accumulator so wide records, wide blocks,
and machines with many states (like Omega D's 786-state parser) do not consume
one Gamma call frame per item. Case and receiver-method namespaces are disjoint.
When an authored `Main::main` candidate exists, duplicate `Main`, `Console`,
`Main.console`, `Console` members, and `Main::main` defer to the entry check;
unrelated duplicates stay in the ordinary census, and ambiguous owners infer no
boundary or data kind.

Type formation walks every authored type after the census with explicit
placement context (stored, parameter, local, return, nested). It derives
array-length, mixed-data, standalone `u8`, misplaced `never`, forbidden view
(suppressing nested errors inside the view), sealed `Console`, unknown name, and
recursive-value errors independently, merging by packed offset and treating
distinct reasons at the same offset as an internal error. Accepted programs keep
explicit record/sum rows (so `data X {}` is a zero-field record) and direct
containment edges. Recursion checks each edge with a visited-owner walk, marking
every cycle edge without expanding shared acyclic subgraphs. Candidate identity
is `(reason, offset)` with equality derived from the reason table rather than a
separate discriminator. Recursion, member, declaration, statement, state,
data-shape, and unknown-owner folds reverse their input spines and merge right
to left (`min(parameters, min(body, suffix))`) to keep bounded call depth while
preserving exact conflict associativity, pinned by the
[checking-invariant controls](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/checking-invariants/README.md).
Type formation ends with the entry check: without an authored `Main::main`, it
returns only `MissingEntry` at source extent; once one exists, all missing or
malformed entry pieces return `InvalidEntry` via tail-recursive scans that never
short-circuit. Entry facts stay separate from body/control errors.

The resolution catalog stores one row per top-level declaration, keeping
members, cases, bodies, and states in their original AST nodes. It classifies
qualified machine owners without numeric node IDs, supports exact lookups, and
compares types by nominal name and semantic array length. Constructor and
receiver-machine lookups are separated by syntax; unqualified receivers reject
at `&`, receiverless qualified machines reject at the first nonreceiver token,
and unresolved qualified machine owners report `UnknownName` even if unused. A
neutral minimum-offset bucket deduplicates identical `(reason, offset)` pairs
and flags distinct ties as internal errors without using traversal or reason
order to break ties.

Ordered local resolution walks every entry, state, and transition expression.
Machine parameters stay in scope across states; state parameters and lets stay
body-local; entry locals never leak into states; transition binders stay
arm-local. Each body precollects pending lets so referencing a current or later
let reports `UseBeforeInitialization` while missing names report `UnknownName`.
Resolved refs key by expression kind plus exact span so postfix nodes never
borrow their base's fact. Call heads, discarded statements, and transition
continuations keep distinct expression-use facts.

The same expression pass derives complete value/place facts without a second
recursive checker. Integer, char, and Boolean literals are `i32`; strings are
immutable `&[u8]`; parameter/local reads keep value type and optional place
(immutable views have no place; `u8` reads as `i32` while keeping a `u8` place).
Groups preserve value/place; unary `-` and binary ops require `i32` operands and
yield non-place `i32`, keeping resultless/`never` errors independent and never
inventing mismatches when a sibling failed.

Direct qualified constructors, unqualified calls (including grouped heads and
discarded statements), data-receiver calls, and sealed-`Console` calls all share
one callable table and signature-checking join. Constructors and machines stay
separate by syntax; arguments check independently; arity depends only on the
admitted target and count; and result typing waits for all argument values.
Stored `u8` constructor payloads accept `i32` (range-checked at runtime as
`ByteRange`). Bare resolved machines in value positions report `TypeMismatch`.
In call position, unqualified machines resolve before locals; absent heads keep
local `UnknownName`/`UseBeforeInitialization`, while noncallable locals report
`TypeMismatch`. `self` resolves as an ordinary named binding installed by
receiver machines (inherited by states, `UnknownName` outside). Same-spelled
record fields fall back to fields unless called, and same-spelled sum cases stay
disjoint. Bare heads and outer calls keep separate callable rows so execution
queries only the exact call node.

Explicit transition applications check both the enclosing machine's states and
unqualified machines before arity or argument typing: matching both rejects as
`InvalidControlTarget`; matching only a state stores a separate state-call row
(not a callable or value); matching a machine or receiver/boundary call uses the
callable table. Grouping normalizes lookup without changing the anchor. Bare
states, bare machines, constructors, static receiver spellings, and noncallable
values reject before arity/type checks; grouping an invalid call head keeps the
outer `(` anchor and never hides `InvalidControlTarget`.

Transition subjects resolve to `i32` or a nominal sum. Patterns check
independently per arm: scalar selectors compare by `i32` value (`true`/`1` and
`false`/`0`, ignoring leading zeros), qualified cases keep owner/member IDs,
compatible patterns claim identity before arity checks (so repeats report
`DuplicatePattern` even if the first fails arity), and only complete case
patterns type their payload binders (`u8` reads as `i32` with a `u8` place).
Four progress levels replace the old `Resolved | Complete` split. Grammar allows
at most one final wildcard (a pattern after `_` is `UnexpectedToken`; redundant
final `_` is valid); missing sum coverage reports `NonexhaustiveSum` at the
subject once all patterns finish.

Record projections keep owner and field IDs, inheriting places from place bases
(`u8` reads as `i32` with a `u8` place). Array indexing follows the same rule;
view indexing never yields a place. `.len` yields non-place `i32`, and slices
yield immutable views; indexes and bounds require `i32` and check range at
runtime (`Bounds`). Call-head field selectors classify against the receiver
before field fallback; record fields literally named `len` or `as_slice` stay
ordinary fields. Missing members report `UnknownName`; wrong member kinds,
unsupported contextual receivers, and non-`i32` indexes/bounds report
`TypeMismatch`; resultless/`never` bases keep their category/terminal errors.
Binary, index, and slice checks wait for complete nonterminal operands before
firing parent `TypeMismatch`; misplaced `never` anchors at its call head.

Following the dependency DAG, no parent fact or error fires while a child fact
is missing. Direct call/constructor arguments anchor resultless `TypeMismatch`
at the argument start (including outer `(`) and grouped `never` at its call head
independently of callee admission or arity. `let` and `assert` require complete
values; assignment checks left place and right value independently before
comparing against the stored type (allowing `i32` into `u8`).

The enclosing machine's return type propagates to entry, state, and arm returns.
A standalone `never` statement flags the first following executable construct at
its terminating delimiter while still checking all later children; a transition
after `never` checks its subject, patterns, and continuations without deriving
subject admission or sum coverage (preventing a parent `TypeMismatch` from
masking `InvalidTerminal`, while keeping independent `UnknownName` errors).
Suppressed continuation heads still resolve names and check arguments without
running control-admission or arity checks. Five local block-exit effects handle
falloff, returns, machine continuations, `never` calls, and state transfers
without reachability analysis. The body candidate bucket promotes zero errors to
acceptance, one error to rejection, and same-offset reason ties to internal
failure. `.as_slice` receiver checks and `array.as_slice()` rejection are
implemented.

## Contract-derived conformance plan

This compact matrix derives from [`../LANGUAGE.md`](../LANGUAGE.md) for
execution through the Delta-written evaluator compiled under
`ConformanceBytesV1` with [`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md). It matches
the current language rules: mandatory receivers on qualified data machines,
case/receiver-method name reuse, ordinary `self` lookup, and no static
receiver-machine calls.

| Area | Positive controls | Negative controls and exact obligation |
| --- | --- | --- |
| Source and lexical phase | all permitted ASCII/trivia; every keyword/operator boundary; decoded character and string escapes | each of the six lexical reasons; first invalid byte/opening token; a lexical failure wins over every parse or later-phase defect |
| Syntax | every type, expression, statement, terminal, transition, boundary/data/machine/state form; comments between tokens; exact nonempty EOF; one optional final transition wildcard | `UnexpectedToken` at the offending token, including `&` where an unqualified machine parameter must begin, a pattern after `_`, and negative pattern `-`; `UnexpectedEnd` at source extent; empty source; missing/trailing delimiters; positive, array-length, and postfix-decorated `2147483648`, while direct unary `-2147483648` parses |
| Declaration census | owner/unqualified-machine spelling reuse; qualified versus unqualified machine distinction; case/receiver-method spelling reuse; member/local reuse; local reuse across entry, distinct states, and sibling transition arms | boundary/data owner collision; duplicate exact machine/member/payload/parameter/state/let/transition binder; active machine/state/local/binder shadowing; globally earliest declaration-start coordinate across `DuplicateName` and `InvalidBoundary`; ambiguous owner contributes no inferred boundary kind |
| Type and body checking | forward owners/machines/states; empty and nonempty records; finite sums/arrays; views only in admitted positions; unordered exact `Console` member signatures; complete scalar and sum transitions, including redundant final wildcard | zero-array, mixed-data, misplaced-`never`, escaping-view, and sealed-`Console` cases; absent/malformed/duplicate/competing entry shapes; category/semantic-duplicate/arity/missing-coverage transitions; every reason from `UnknownType` through `NonexhaustiveSum`, at its exact structural anchor; no reason-table tie-break |

Name-census pairs covered by row 3:

- a type owner and an unqualified machine may share a name, while boundary and
  data owners may not;
- `parse` and `Owner::parse` are distinct machines, while duplicate owner/name
  pairs collide;
- a case and receiver method on one data owner may share a name;
- fields and cases share the data-owner member scope, while a member and local
  may share a name;
- machine parameters collide across entry and all states; state parameters and
  lets collide only in their own body;
- entry and sibling states may reuse local names.

Transition-binder tests check sibling-arm reuse, cross-arm `UnknownName`, and
in-arm or outer-scope `DuplicateName`. Because binders collect before case/arity
checks, two-round tests pin `DuplicateName` before `UnknownName` and
`DuplicateName` before `ArityMismatch`. Mixed tests check both source orders of
`DuplicateName` and `InvalidBoundary`, plus an ambiguous owner reporting only
its duplicate.

Type-formation tests cover lengths 1 and `INT32_MAX`, zero-field records, stored
or nested `u8`, `never` only as outer return type, views only as parameter/local
roots, and `Console` only at `Main.console`. Negative cases cover zero length,
mixed data, standalone `u8`, misplaced `never`, forbidden outer views
(suppressing nested errors under `EscapingView`), other `Console` placements,
and internal-error reason collisions. Storage-profile controls test unused large
types, excessive arrays, decisive array coordinates, aggregate-only exhaustion,
`INT64_MAX` capping, `requested > limit` refusals with no Epsilon output, and
overflow-safe zero-size and `INT64_MAX` multiplication without Delta traps.

Transition tests cover patterns after `_`, repeated `_`, exhaustive sums with
redundant `_`, mismatched scalar/case patterns, duplicate cases before arity,
missing coverage at the subject, scalar equivalence (`true`/`1`, `false`/`0`,
leading zeros), two-round `NonexhaustiveSum` reveal after fixing earlier pattern
errors, and runtime `NonExhaustiveTransition` for unmatched scalars.

Catalog, local-resolution, and expression-fact tests cover forward owners,
unknown qualified owners, owner/machine name reuse, qualified vs. unqualified
machines, case/method reuse, mandatory `()` on zero-arg calls, state reuse
across machines, parameter/let visibility, `UseBeforeInitialization` vs.
`UnknownName`, entry/state isolation, arm-local binders, same-start postfix
nodes, literal/read/group/math facts, record fields, `u8` read/place splitting,
array vs. view indexing, slice bounds, `.len`, `self` receiver binding, grouped
data/`Console` receiver calls, field fallback, field/method call selection,
static-machine rejection, receiver place checks, unknown members, and chained
resultless/`never` receivers. Array-view tests add place-valued arrays,
`array[select_index()].as_slice`, view `.as_slice` (`TypeMismatch`), non-place array
(`InvalidPlace`), `array.as_slice()` (`TypeMismatch`), record field `as_slice`,
and `compute().as_slice = value` reporting only the inner `InvalidPlace`. Constructor vs.
method tests cover nullary/payload cases, same-name case/method and
field/method, unqualified `&`, explicit `()`, and static receiver rejection.
Transition tests add bare zero-arg state, bare parameterized state, bare
machine, and state/machine collision (all `InvalidControlTarget`, only bare
machine keeping callable lookup). Dependency-DAG tests cover unresolved callee
vs. place, wrong arity alongside failing argument, resultless/`never` value use,
projection anchors, let/assign/assert/return checks, grouped argument anchors
without reason ties, and all local block-exit effects, unused states, cycles,
continuation calls, post-`never` delimiters, falloff braces, and once-evaluated
`.as_slice`.

Runtime tests must trigger all nine traps—`Overflow`, `DivisionByZero`,
`SignedDivisionOverflow`, `ShiftCount`, `ByteRange`, `Bounds`, `NonBoolean`,
`Assertion`, and `NonExhaustiveTransition`—preserving exact prior stdout.
Resource tests are parameterized by the active profile and verify exact admitted
and off-by-one refused limits for source, storage, recursion/steps, and output
with zero Epsilon output on exhaustion.

## Completion state

- `epsilon_compiler.delta.sources` matches [`../LANGUAGE.md`](../LANGUAGE.md)
  and compiles through Delta and Gamma into the canonical receipt;
- the section-11 EREQ envelope, canonical observations, and EEOUT refusal frames
  are implemented in [`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md) (the
  diagnostic profile stays in [`EVALUATOR_PROFILE.md`](EVALUATOR_PROFILE.md));
- full Omega D execution runs in
  [`tests/bootstrap/interpreted/epsilon/d-composition/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/d-composition/README.md);
- the independent `CheckEpsilon`/`RunEpsilon` model lives in
  [`tests/bootstrap/interpreted/epsilon/refinement/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/refinement/README.md)
  and checks byte-for-byte agreement and negative mutations;
- checking every expression, statement, state, trap, and Console rule remains
  governed by the standing conformance clause: fix any bug a D slice or test
  exposes.

New validation here must test the Delta evaluator executing Epsilon; Alpha code
generation belongs to Omega D and C. Active migration work is tracked in
[`TASKS_BOOTSTRAP.md`](../../../TASKS_BOOTSTRAP.md).

## Deletion condition

Keep this directory because its path is part of the canonical bootstrap chain.
Delete any child that does not build, implement, or test
`manifested Delta evaluator closure + Epsilon source → RunEpsilon`; replace this
directory only atomically under an explicit bootstrap-topology change.
