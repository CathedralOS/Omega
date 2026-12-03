# Epsilon interpreter

The Delta modules in this directory check and execute Epsilon programs. The
[entry](../interpreter.delta) receives the source and stdin and publishes the
result. The [compiler](../compiler/) also uses the frontend to check source
before it emits Delta.

[`../LANGUAGE.md`](../LANGUAGE.md) is the normative Epsilon v1 contract.
It is self-contained: a compiler, sample corpus, historical implementation, or
Omega document cannot amend Epsilon by acceptance.

The ratified [expression-arm result rule](../LANGUAGE.md#8-machines-states-and-transitions)
aligns transition values and terminal call results with Omega, with `{}` for
resultless completion. The current evaluator and admitted source closure still
use the earlier arm-return profile. Their coordinated migration and identity
revalidation are deferred under **OMEGA-D** in [TASKS_BOOTSTRAP.md](../../../TASKS_BOOTSTRAP.md);
this documentation decision changes no admitted artifact or proof identity.

Declaration identity, type formation, body/control premise dependencies, and
entry diagnostics belong to the [language contract](../LANGUAGE.md#4-names-types-and-closure-checking).
Its [resource classification](../LANGUAGE.md#10-resource-classification) separates
valid source from bounded realization; implementation status below does not
amend either contract.

## Construction edges

```text
Delta-written Epsilon evaluator + Epsilon-written bootstrap compiler
  └─ Gamma evaluation or source-built compiled VM execution
     └─ running bootstrap compiler

Remaining: bootstrap compiler + Omega compiler source + alpha_bootstrap
  └─ first Omega compiler tape
```

The existing composition runs Epsilon and compiles exercised scalar Omega
programs to Alpha tapes. It has not constructed the Omega compiler from its
source. The [bootstrap compiler](../../omega/compiler/README.md) records implemented
coverage and explicit refusals; the [compiled VM peer](../../../wiki/development/bootstrap/compiled-alpha.md)
records its source construction and trust inputs. The first Omega compiler
must then rebuild the same Omega compiler source reproducibly.

## Implementation status

- [`FEATURE_LEDGER.md`](FEATURE_LEDGER.md) records Epsilon feature rationale and
  change control.
- [`epsilon_compiler.delta`](epsilon_compiler.delta) is the in-progress
  Delta-written evaluator's entry; `epsilon_compiler.delta.sources` orders the
  concept-owned authoring members into one exact Delta translation unit.
  The source currently
  contains final compiler material through complete parsing, the
  source-shaped identity census including receiver-only qualified-machine
  syntax, structural type formation including final reserved entry-shape
  judgment, the source-backed resolution catalog, ordered local-value
  resolution, exact scalar and aggregate value/place facts, one generalized
  callable ledger, direct
  qualified applications, grouped/unqualified machine applications and
  discarded postfix-statement category admission in settled non-continuation
  contexts, ordinary named receiver binding for `self`, named-data
  receiver applications, exact sealed-`Console` receiver applications, and
  explicit transition state applications with state/machine collision
  rejection and separate state completion custody, transition subject,
  resolved-case, complete payload-binder, and retained sum-coverage facts,
  settled field/index/slice projection failures, scalar and argument-
  `never` category joins, let/assignment/assert and explicit-return relations,
  first-following-statement terminal flow.
  Bare-state-transfer checks, receiver-only qualified machines, resultless-argument
  anchors, entry diagnostics, and transition-pattern diagnostics are implemented.
  Every grammar-level expression, statement, control, and Console form has a
  staging execution path; there is no private `Unsupported` fallback. This is
  not complete conformance or checked evaluator refinement. Remaining work is
  contract-derived checking/runtime conformance and resource-contained storage
  realization.
  The canonical evaluator boundary and `main` are realized by
  [`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md): the packed closure plus the bound
  [`interpreter.delta`](../interpreter.delta)
  source compiles to the canonical receipt that consumes the EREQ envelope and
  publishes canonical observations or EEOUT refusal frames within the
  evaluator's current construct coverage. Complete-D composition and
  `RunEpsilon` refinement over the exact D closure member sources share
  each base execution in
  [`tests/bootstrap/interpreted/epsilon/d-composition/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/d-composition/README.md).
  The independent model and synthetic language corpus remain in
  [`tests/bootstrap/interpreted/epsilon/refinement/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/refinement/README.md).
  The
  current fact pass does enforce contextual receiver/result relation and
  separate array-view extra-call rejection.
  The [execution status](#validation-and-completion) below describes the
  staging executor and its remaining conformance obligations.

The real evaluator edge owns its contract-derived positive/negative suite.

## Boundaries

- Epsilon is independent of Omega even when spelling overlaps.
- The Epsilon evaluator is written in Delta. Its Gamma receipt can execute
  through the Gamma evaluator or the source-built Gamma compiler's Alpha tape.
- The Epsilon-written bootstrap compiler must support enough specified Omega
  to construct the Omega-written compiler. Its current scalar subset is not
  that complete source construction.
- All fixed capacities are source-visible bounds, explicit profile parameters,
  or private budgets whose exhaustion is `Incomplete` and publishes no tape.
- Shell and Python may invoke tests or stamp tapes. They may not parse, lower,
  manufacture semantic evidence, or become compiler stages.
- The Rust compiler remains a comparator, not a producer in the canonical
  sequence.

Active work is tracked in
[`../../TASKS_BOOTSTRAP.md`](../../../TASKS_BOOTSTRAP.md).

## Retention inventory

| Retained child | Canonical role | Deletion condition |
| --- | --- | --- |
| `../LANGUAGE.md` and `FEATURE_LEDGER.md` | Normative contract and feature/change rationale. | Replace only with synchronized contracts and customer gates. |
| `EVALUATOR_PROFILE.md` | Derived resource/request/observation profile of the composed diagnostic edge against the selected lower chain, with exact/adjacent refusal witnesses. | Replace only with a re-derived profile on a changed diagnostic composition. |
| `EVALUATOR_ENTRY.md` | Realized section-11 request/observation envelope, canonical receipt composition, and its derived resource profile. | Replace only with a synchronized final-envelope revision on a changed canonical composition. |
| `epsilon_compiler.delta` and `epsilon_compiler.delta.sources` | Evaluator entry and exact ordered Delta source closure. | Replace only atomically with an admitted immediate-predecessor evaluator edge. |
| Concept-owned source files and folders below | Checking, execution, and shared representations within that closure. | Replace while preserving the exact compiler customer and required conformance evidence. |

Proposed programs without a compiler or a contract-derived test role are not
retained as tests.

## Epsilon evaluator source guide

Start at [`epsilon_compiler.delta`](epsilon_compiler.delta). Its
`epsilon_evaluate_entry_slice` accepts source and sealed input, checks the source,
distinguishes rejection from internal failure, and starts the checked entry
invocation. This library entrance is the evaluator's semantic core, not the
physical request boundary; the canonical `main` is
[`interpreter.delta`](../interpreter.delta)
and this file still exposes no artifact on its own.
The [private execution driver](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/interpreted-omega-experiment/README.md#private-execution-observations)
preserves full `i32` exit codes, trap kinds and stdout prefixes, and rejection
reasons and coordinates in distinct tagged results. Its transport is not a new
normative Epsilon request or observation envelope.
[`EVALUATOR_PROFILE.md`](EVALUATOR_PROFILE.md) derives that edge's explicit
resource, request, and observation profile against the selected lower chain,
including the exact/adjacent refusal witnesses and the sparse-storage account.
The canonical evaluator `main` and request/observation envelope are realized
separately: [`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md) defines EREQ v1, the
canonical observation grammar, the EEOUT refusal frame, the carry of every
lower-chain refusal status to the outer `Incomplete`, and the bound
canonical receipt, gated by
[`tests/bootstrap/interpreted/epsilon/evaluator-entry/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/evaluator-entry/README.md).

## Follow the program

| Area | Entrance and ownership |
| --- | --- |
| Compiler source | [`source.delta`](source.delta) validates byte windows and owns source-relative reads. [`representations/source.delta`](representations/source.delta) defines their private representation; runtime views and Console bytes are separate. |
| Checking | [`checking/check.delta`](checking/check.delta) sequences parsing and checking. Its subfolders own declarations, types, catalogs, resolution, calls, expressions, and control judgments. |
| Lexical validation | [`lexical/validation.delta`](lexical/validation.delta) validates source bytes and lexical forms; [`tokens.delta`](lexical/tokens.delta) provides syntax-token lookahead. |
| Parsing | [`parsing/machine_declarations.delta`](parsing/machine_declarations.delta) assembles the program from declarations. Sibling files own expressions, transitions, statements, blocks, and data declarations. |
| Execution | [`execution/invocation.delta`](execution/invocation.delta) selects the entry and resumes states. [`control/blocks.delta`](execution/control/blocks.delta) coordinates statements and terminal control. |
| Calls | [`execution/calls.delta`](execution/calls.delta) dispatches checked callable identities. [`calls/receivers.delta`](execution/calls/receivers.delta) selects the receiver place; [`arguments.delta`](execution/arguments.delta) captures value arguments; [`calls/parameters.delta`](execution/calls/parameters.delta) installs and releases callee homes. |
| Expressions | [`execution/expressions.delta`](execution/expressions.delta) dispatches expression forms and carries effects into scalar operations, calls, and storage access. |
| Sums | [`execution/sums/construction.delta`](execution/sums/construction.delta) captures checked constructor payloads; [`defaults.delta`](execution/sums/defaults.delta) normalizes lazy zero sums. [`transitions.delta`](execution/sums/transitions.delta) selects checked cases; [`bindings.delta`](execution/sums/bindings.delta) establishes independent arm-local payload homes. |
| Runtime references | [`execution/references.delta`](execution/references.delta) prepares the shared index and complete linear fallback. [`rows.delta`](execution/references/rows.delta) sequences expression ledgers; [`control_rows.delta`](execution/references/control_rows.delta) selects state, subject, and completed-pattern records. [`construction.delta`](execution/references/construction.delta) owns interval insertion, [`buckets.delta`](execution/references/buckets.delta) preserves typed ledger order, and [`lookup.delta`](execution/references/lookup.delta) delegates exact queries. |
| Projections | [`execution/projections/fields.delta`](execution/projections/fields.delta) selects checked record fields and contextual array/view members; [`indexes.delta`](execution/projections/indexes.delta) evaluates indexes and checks bounds before access. |
| Views | [`execution/views/slices.delta`](execution/views/slices.delta) sequences base and bound evaluation. [`backing.delta`](execution/views/backing.delta) reads ultimate backing and implements place-only `.as_slice`; [`strings.delta`](execution/views/strings.delta) decodes literal bytes. |
| Storage | [`execution/storage/homes.delta`](execution/storage/homes.delta) owns runtime roots, reads, writes, and reclamation. [`places.delta`](execution/storage/places.delta) walks projection paths; [`children.delta`](execution/storage/children.delta) selects record-field or indexed-array access. [`arrays.delta`](execution/storage/arrays.delta) validates array extents and delegates to [`arrays/lookup.delta`](execution/storage/arrays/lookup.delta) and [`arrays/updates.delta`](execution/storage/arrays/updates.delta). [`liveness.delta`](execution/storage/liveness.delta) retains backing roots needed by surviving state views. |
| Console | [`execution/console.delta`](execution/console.delta) sequences argument effects and selects the operation. [`console/input.delta`](execution/console/input.delta) advances sealed input; [`console/output.delta`](execution/console/output.delta) owns byte/line output and exit. |
| Runtime operations | [`execution/statements.delta`](execution/statements.delta) applies statements. `scalars/` and `control/` own scalar operations and block/state control. |
| Shared representations | [`representations/`](representations) groups syntax, parsing outcomes, checked facts, diagnostics, and execution values by concept. |

The 96 authoring members have at most 450 lines each; the root entrance has 26.
Files end at complete top-level Delta forms. They are not independent Delta
modules: they share one translation unit and the language gains no imports.
The binary-operator and scalar-outcome declarations have separate shared leaf
owners so the independent compiler's pure target needs no Epsilon syntax tree
or evaluator dispatch. The ordered packed translation unit remains byte-exact.

## Exact source closure

[`epsilon_compiler.delta.sources`](epsilon_compiler.delta.sources) is the
ordered source authority. Its `DeltaSourceClosureV1` rows bind a stable member
identity, byte length, SHA-256 digest, and relative path. Declaration order is
explicit. Directory enumeration never selects order; forward definitions share
the same translation unit.

`mbx xtask source-closure` checks those
rows, closed ASCII source bytes, canonical nonsymlink member paths, and exact
source inventory, then concatenates bytes without separators. It does not parse
or lower Delta. Bootstrap callers use `OMEGA_PATH_EPSILON_EVALUATOR_SOURCES`
from the shared role registry rather than reading the entrance as the full source.

The packed evaluator is 12,209 lines / 622,547 bytes, SHA-256
`ea40be3725182119158e0a8ecd72ff72dcba5aa42be2488cd6cb0503b7f55639`.
The manifest itself is 16,780 bytes, SHA-256
`f99a4552727b91c99a3e6294538a0208435b09532cd6c2cdc3321e0eca1a3065`;
`tools/bootstrap/epsilon/evaluator_env.sh` checks both identities against every
materialization. The [portable envelope profile](../../../tests/bootstrap/interpreted/epsilon/README.md)
checks refusals for each byte of the claimed closure digest.
A digest is an identity check on the bytes being evaluated, not a proof that
the evaluator implements Epsilon.

The public entry appends [interpreter.delta](../interpreter.delta) to the
packed evaluator. The Delta compiler produces a 709,282-byte Gamma program
from that source. The [entry contract](EVALUATOR_ENTRY.md) gives its identity
and request format. One [executable test](../../../tests/bootstrap/interpreted/omega-executable/README.md)
appends its own diagnostic driver to exercise a private frame instead.

When editing a member, update its manifest length and digest; change membership
explicitly when adding or removing source. Update exact test identities only
after reviewing the semantic change and its generated receipt.

Compiler source is a bounded view over existing Delta `Bytes`, not a newly
constructed byte tree. `epsilon_source_view` admits the origin before subtracting
it from the backing length, then checks the window extent. `epsilon_source_byte`
requires a factory-established view and checks its relative index before adding
the origin. Invalid reads retain ordinary Delta `Bytes` failure; they never
substitute a dummy byte or expose the private header or sealed stdin. No new
Delta or Gamma primitive is involved.

Raw-source checking and evaluation entrances wrap the complete byte sequence;
their view-taking counterparts share the same checking and execution judgments.
The framed driver selects only its source window. Syntax, checked facts, and
diagnostics keep source-relative offsets, independent of the backing origin.
Invocation contexts retain that view for name lookup and string decoding, while
Console starts at the first input byte after the source and advances to the
end of the same request. A read at the end returns EOF. Both entries validate
the source extent before creating the cursor. Output, decoded literals and
Epsilon runtime views retain their existing byte storage.

Runtime reference lookup uses a derivative index, not a replacement checked
program. Entry builds an immutable interval tree over source-start coordinates.
Each branch retains its canonical midpoint, calculated and checked during
construction. Lookup validates that the saved split lies inside the current
interval and descends without recomputing midpoint division.
Each leaf retains separate ordered local, field, callable, state-application,
transition-subject, and completed-pattern ledgers. Original lookup helpers still
own exact kind/span matching and progress precedence. Callable grouping is
normalized before bucket selection; other queries retain their exact targets.
State rows preserve both Complete and Resolved records, while only Complete
pattern records enter the index. Missing completion cannot become executable.
All invocations share the tree, never their local values or roots. Invalid build
premises retain all six original query ledgers, including incomplete pattern
facts, in a linear fallback. Coverage remains in the unchanged checking ledger
and has no runtime query. Construction allocates logarithmic paths in the
existing Gamma pair arena; it neither enlarges that profile nor establishes
Epsilon's final physical storage bounds. A cached split adds one integer payload
to each branch; it does not add a separate tree level or change leaf identity.
Current Delta constructor lowering represents that payload with one additional
Gamma pair per branch reconstruction, including paths superseded by later inserts.

## Validation and completion

Call checking reuses the newest resolved-callable fact only when its kind and
both span endpoints identify the current application. Children are checked
first; receiver and unqualified callable resolution then prepend that exact
fact. A resolved callable head has no value result to find, so this case avoids
searching the accumulated whole-source expression ledger. Other heads retain
the original value-category lookup and diagnostic ordering. This adds no index,
cache, representation, or language/profile change. The
[checking controls](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/checking/README.md) cover nested
same-start calls, grouped/local value heads, and independent argument errors.

From the repository root:

```sh
sh tests/bootstrap/interpreted/source-closure.sh
sh tools/bootstrap/check-chain-hygiene.sh
sh tests/bootstrap/interpreted/epsilon/checking/run.sh
sh tests/bootstrap/interpreted/epsilon/checking-invariants/run.sh
sh tests/bootstrap/interpreted/epsilon/runtime-references/run.sh
sh tests/bootstrap/interpreted/epsilon/runtime-invariants/run.sh
sh tests/bootstrap/interpreted/epsilon/array-storage/run.sh
sh tests/bootstrap/interpreted/epsilon/source-views/run.sh
sh tests/bootstrap/interpreted/epsilon/interpreted-omega-experiment/run.sh
sh tests/bootstrap/interpreted/epsilon/evaluator-entry/run.sh
sh tests/bootstrap/interpreted/epsilon/refinement/run.sh
sh tests/bootstrap/interpreted/epsilon/d-composition/run.sh
sh tests/bootstrap/interpreted/delta/staged-compiler/run.sh
```

[Implementation notes](implementation_notes.md) describe the supported checking
and execution slices and their conformance controls.
The staging executor supports unqualified calls, value/resultless returns,
effect-threaded expressions, record/fixed-array/sum value copies, nested receiver
places, and independent recursive invocation homes. Runtime places distinguish
instances by root identifier and checked field/index path. Scope exit releases
local roots without reusing their identifiers, retaining backing roots still
referenced by views passed to the next state. Views retain literal, live-place,
or existing snapshot backing and expose no assignable place; strings, range
slices, `.as_slice`, indexing, lengths, and all four
Console operations execute in this staging path. Sparse typed zero homes avoid
eager array allocation; they do not establish the final application's physical
storage profile. Record fields share immutable AVL subtrees keyed by checked declaration coordinates.
A write of the existing integer value preserves the root, including a sparse
zero default. The write still checks its destination, range and index.
The projection entrance admits only a data-owned field and carries its owner
start/end, member start/end, and field type into runtime storage. Comparisons
check member coordinates first, then both owner coordinates; they do not unpack
syntax declarations or compare names. The original checked ledger remains the
authority. The type supplies zero defaults, not identity, and root identifiers
still distinguish runtime instances. Replacing two syntax payloads with four
coordinates and a type adds three Gamma payload pairs per new projection;
existing projections and immutable child lists remain shared. There is no new
index, primitive, or resource provision.
The [complete-D comparison](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/omega-parser/README.md#field-identity-comparison)
supports retaining this representation: both runs pass, with 43.25% less
wall time and 0.40% more cumulative pair allocation in the measured pair.
Those results are customer-specific and include concurrent-run caveats.
The [field controls](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/runtime-invariants/README.md) isolate
all four coordinates and reject invalid projection owners and sum cases.
Record snapshots and nested-place updates retain their ordinary execution tests;
array children use an immutable interval tree keyed by element index. Reads and
updates traverse at most 31 partitions, independent of the number of populated
elements, and updates share untouched branches. Parent reconstruction has its
own stack, separate from either child representation. The
[array-storage gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/array-storage/README.md) covers an
ordinary fill/read workload and private malformed-path controls.
Sum constructors, first-case zero defaults, checked case
transitions, and copied payload binders have staging execution paths. The
[immediate payload establishment rule](../LANGUAGE.md#epsilon-constructor-payload-establishment-order)
traps as `ByteRange` at a failing byte payload before later arguments run,
preserving earlier output. This is not full evaluator completion. Remaining
conformance obligations and final composition with D remain open.
The [runtime-invariant controls](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/runtime-invariants/README.md)
exercise internal-failure defenses with synthetic state that bypasses checking;
they do not claim additional admitted Epsilon behavior or final publication.
The [source-window controls](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/source-views/README.md) compare
raw and bounded source routes, source-relative diagnostics, validated extents,
and failure before publication for invalid internal source indexes.
[LANGUAGE.md](../LANGUAGE.md) governs semantics;
[TASKS_BOOTSTRAP.md](../../../TASKS_BOOTSTRAP.md) owns remaining work.
