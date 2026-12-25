# Epsilon language and interpreter

The compiler and evaluator share the syntax, checking and execution helpers
in this directory. Only [interpreter/](interpreter/) contains the evaluator-specific
Delta modules. The
[entry](../interpreter.delta) reads source and stdin and emits the result. The
[compiler](../compiler/) shares this frontend to check source before emitting
Delta.

[`../LANGUAGE.md`](../LANGUAGE.md) is the canonical Epsilon v1 spec. It stands
alone: no compiler, sample corpus, old implementation, or Omega document can
alter Epsilon by accepting different code.

The ratified [expression-arm result rule](../LANGUAGE.md#8-machines-states-and-transitions)
matches Omega for transition values and terminal call results, using `{}` for
resultless completion.

Declaration identity, type formation, body/control rules, and entry checks are
specified in the [language contract](../LANGUAGE.md#4-names-types-and-closure-checking).
Its [resource classification](../LANGUAGE.md#10-resource-classification)
separates valid source from bounded execution limits; implementation status
below never changes those rules.

## Construction edges

```text
Delta-written Epsilon evaluator + Epsilon-written bootstrap compiler
  └─ Gamma evaluation or source-built compiled VM execution
     └─ running bootstrap compiler

Remaining: bootstrap compiler + Omega compiler source + alpha_bootstrap
  └─ first Omega compiler tape
```

This chain runs Epsilon and compiles tested scalar Omega programs to Alpha
tapes, but it does not yet build the full Omega compiler from source. The
[bootstrap compiler](../../omega/compiler/README.md) lists implemented features
and explicit refusals; the [compiled VM peer](../../../wiki/development/bootstrap/compiled-alpha.md)
documents its build and trust inputs. Once built, the first Omega compiler must
rebuild its own source reproducibly.

## Implementation status

- [`FEATURE_LEDGER.md`](FEATURE_LEDGER.md) tracks feature rationale and change
  control.
- [`interpreter/epsilon_compiler.delta`](interpreter/epsilon_compiler.delta) is the Delta evaluator's
  library entry; `epsilon_compiler.delta.sources` orders its files into one
  Delta translation unit. It currently implements full parsing, scoped name
  collection (including receiver-only qualified machines), type formation
  (including entry-shape checks), the resolution catalog, ordered local
  resolution, scalar/aggregate value and place tracking, a unified callable
  table, direct qualified calls, grouped/unqualified machine calls, discarded
  call statements, ordinary receiver binding for `self`, named-data and
  `Console` receiver calls, explicit state transfers (rejecting state/machine
  name collisions), transition subjects, case/binder/coverage checks, field/
  index/slice checks, scalar and argument `never` checks, let/assign/assert/
  return checks, and post-`never` dead-code checks. Bare state transfers,
  receiver-only qualified machines, resultless-argument anchors, entry checks,
  and transition-pattern errors are all implemented. Every grammar construct has
  an execution path with no `Unsupported` fallback. Remaining work is full
  spec-derived conformance testing and resource-bounded storage. The canonical
  entry and `main` live in [`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md): combining
  the packed library with [`interpreter.delta`](../interpreter.delta) builds the
  canonical receipt that parses EREQ requests and emits canonical observations or
  EEOUT refusal frames. Full-D execution and `RunEpsilon` comparison share base
  runs in
  [`tests/bootstrap/interpreted/epsilon/d-composition/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/d-composition/README.md),
  while the independent reference model and synthetic tests live in
  [`tests/bootstrap/interpreted/epsilon/refinement/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/refinement/README.md).
  The checker also enforces contextual receiver/result types and rejects
  `array.as_slice()`. See [execution status](#validation-and-completion) for
  details.

The canonical evaluator owns its spec-derived positive and negative test suite.

## Boundaries

- Epsilon is independent of Omega even where syntax overlaps.
- The Epsilon evaluator is written in Delta. Its Gamma output runs either in the
  Gamma evaluator or as an Alpha tape from the source-built Gamma compiler.
- The Epsilon-written bootstrap compiler must support enough Omega to build the
  Omega-written compiler; today's scalar subset is not yet enough.
- Every fixed limit is either a source-visible bound, an explicit profile limit,
  or a private budget whose exhaustion returns `Incomplete` and emits no tape.
- Shell and Python scripts may run tests or stamp tapes; they may not parse,
  lower, synthesize semantic data, or act as compiler stages.
- The Rust compiler is a comparator only, never a build step in the bootstrap
  chain.

Active work is tracked in GitHub issues under [bootstrap/CONTRACT.md](../../CONTRACT.md).

## Retention inventory

| Retained child | Canonical role | Deletion condition |
| --- | --- | --- |
| `../LANGUAGE.md` and `FEATURE_LEDGER.md` | Canonical spec and feature/change rationale. | Replace only with synchronized specs and tests. |
| `EVALUATOR_PROFILE.md` | Resource, request, and observation profile of the diagnostic entry on the lower chain, with exact/adjacent refusal tests. | Replace only when re-derived for a changed diagnostic build. |
| `EVALUATOR_ENTRY.md` | Section-11 request/observation envelope, canonical receipt build, and resource profile. | Replace only with an updated envelope for a changed canonical build. |
| `interpreter/epsilon_compiler.delta` and `epsilon_compiler.delta.sources` | Evaluator library entry and exact ordered Delta file list. | Replace only atomically with a new evaluator stage. |
| Source files and folders below | Checking, execution, and shared data types within that closure. | Replace while keeping the compiler customer and conformance tests passing. |

Do not retain example programs that lack a compiler or spec-test purpose.

## Epsilon evaluator source guide

Start at [`interpreter/epsilon_compiler.delta`](interpreter/epsilon_compiler.delta). Its
`epsilon_evaluate_entry_slice` takes source and stdin, checks the source,
separates source rejections from internal errors, and runs entry execution. That
function is the semantic core, not the wire entry; the canonical `main` is
[`interpreter.delta`](../interpreter.delta), and this library produces no
executable on its own. The
[private execution driver](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/interpreted-omega-experiment/README.md#private-execution-observations)
preserves full `i32` exit codes, trap kinds, stdout prefixes, and rejection
reasons/offsets using private diagnostic tags (not a canonical Epsilon format).
[`EVALUATOR_PROFILE.md`](EVALUATOR_PROFILE.md) records that diagnostic build's
resource limits, refusal tests, and sparse storage.
[`EVALUATOR_ENTRY.md`](EVALUATOR_ENTRY.md) defines the canonical `main`, EREQ v1
envelope, canonical observations, EEOUT refusal frame, lower-chain `Incomplete`
mapping, and canonical receipt, tested by
[`tests/bootstrap/interpreted/epsilon/evaluator-entry/`](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/evaluator-entry/README.md).

## Follow the program

| Area | Entrance and ownership |
| --- | --- |
| Compiler source | [`source.delta`](source.delta) validates byte windows and reads source-relative bytes. [`representations/syntax/source.delta`](representations/syntax/source.delta) defines the private view type; runtime views and Console bytes stay separate. |
| Checking | [`checking/check.delta`](checking/check.delta) runs parsing and checking in order. Subfolders handle declarations, types, catalogs, resolution, calls, expressions, and control flow. |
| Lexical validation | [`lexical/validation.delta`](lexical/validation.delta) checks source bytes and tokens; [`tokens.delta`](lexical/tokens.delta) provides syntax-token lookahead. |
| Parsing | [`parsing/machine_declarations.delta`](parsing/machine_declarations.delta) parses top-level declarations. Sibling files parse expressions, transitions, statements, blocks, and data declarations. |
| Execution | [`interpreter/execution/invocation.delta`](interpreter/execution/invocation.delta) starts entry and switches states. [`control/blocks.delta`](interpreter/execution/control/blocks.delta) runs statements and terminal control. |
| Calls | [`interpreter/execution/calls.delta`](interpreter/execution/calls.delta) dispatches checked calls. [`calls/receivers.delta`](interpreter/execution/calls/receivers.delta) resolves receiver places; [`arguments.delta`](interpreter/execution/arguments.delta) evaluates arguments; [`calls/parameters.delta`](interpreter/execution/calls/parameters.delta) binds and frees callee locals. |
| Expressions | [`interpreter/execution/expressions.delta`](interpreter/execution/expressions.delta) evaluates expressions and threads side effects through operators, calls, and storage reads. |
| Sums | [`interpreter/execution/sums/construction.delta`](interpreter/execution/sums/construction.delta) evaluates constructor payloads; [`defaults.delta`](interpreter/execution/sums/defaults.delta) creates lazy zero sums. [`transitions.delta`](interpreter/execution/sums/transitions.delta) picks matching cases; [`bindings.delta`](interpreter/execution/sums/bindings.delta) creates independent arm-local payload bindings. |
| Runtime references | [`execution/references.delta`](execution/references.delta) builds the lookup index and linear fallback. [`rows.delta`](execution/references/rows.delta) threads expression tables; [`control_rows.delta`](execution/references/control_rows.delta) looks up state, subject, and pattern records. [`construction.delta`](execution/references/construction.delta) inserts into the interval tree, [`buckets.delta`](execution/references/buckets.delta) preserves table order, and [`lookup.delta`](execution/references/lookup.delta) runs exact queries. |
| Projections | [`interpreter/execution/projections/fields.delta`](interpreter/execution/projections/fields.delta) reads checked record fields and contextual array/view members; [`indexes.delta`](interpreter/execution/projections/indexes.delta) checks index bounds before reading. |
| Views | [`interpreter/execution/views/slices.delta`](interpreter/execution/views/slices.delta) evaluates slice bases and bounds. [`backing.delta`](execution/views/backing.delta) reads backing storage and handles place-only `.as_slice`; [`strings.delta`](execution/views/strings.delta) decodes string literals. |
| Storage | [`execution/storage/homes.delta`](execution/storage/homes.delta) manages runtime roots, reads, writes, and cleanup. [`places.delta`](interpreter/execution/storage/places.delta) walks field/index paths; [`children.delta`](interpreter/execution/storage/children.delta) handles record-field and array-index access. [`arrays.delta`](interpreter/execution/storage/arrays.delta) validates array bounds and calls [`arrays/lookup.delta`](interpreter/execution/storage/arrays/lookup.delta) and [`arrays/updates.delta`](interpreter/execution/storage/arrays/updates.delta). [`liveness.delta`](execution/storage/liveness.delta) keeps roots still referenced by live state views. |
| Console | [`interpreter/execution/console.delta`](interpreter/execution/console.delta) evaluates arguments and dispatches Console calls. [`console/input.delta`](execution/console/input.delta) advances stdin; [`console/output.delta`](execution/console/output.delta) handles byte/line writes and exit. |
| Runtime operations | [`interpreter/execution/statements.delta`](interpreter/execution/statements.delta) runs statements. `scalars/` and `control/` implement scalar ops and block/state flow. |
| Shared representations | [`representations/`](representations) defines syntax trees, parse results, checked facts, diagnostics, and runtime values. |

Each of the 96 source files has at most 450 lines; the entry file has 26. Every
file ends on a top-level Delta definition. They are concatenated into one
translation unit, not separate modules (Delta has no imports). Binary operators
and scalar outcomes live in leaf files so the separate compiler's pure target
needs no Epsilon AST or evaluator dispatch.

## Exact source closure

[`epsilon_compiler.delta.sources`](epsilon_compiler.delta.sources) defines the
exact file order. Its `DeltaSourceClosureV1` rows list each file's stable ID,
byte length, SHA-256 hash, and relative path. Declaration order is explicit,
never taken from directory listing; forward references share the same
translation unit.

`./target/release/xtask source-closure` verifies each row, checks ASCII-only bytes and
non-symlink paths, checks there are no unlisted files, and concatenates the
bytes without separators. It never parses or compiles Delta. Callers read
`OMEGA_PATH_EPSILON_EVALUATOR_SOURCES` from the shared registry instead of
treating the entry file as the whole program.

The packed library is 12,786 lines / 649,197 bytes (SHA-256
`402b74d5694ff8557f178772642fec04993506191dfea7c3ec539fb71fff1e6e`). The manifest
is 17,239 bytes (SHA-256
`0f2244b402a0a4bba0fc0aa628cb6194557da3dd0eb39c56d95670f4f228e8cd`).
`tools/bootstrap/epsilon/evaluator_env.sh` verifies both hashes on every build.
The [portable envelope profile](../../../tests/bootstrap/interpreted/epsilon/README.md)
checks mismatch refusals for every byte of the closure hash. A hash verifies
byte identity, not that the evaluator implements Epsilon correctly.

The public entry appends [interpreter.delta](../interpreter.delta) to the packed
library. Compiling that with Delta produces a 744,175-byte Gamma receipt; see
the [entry contract](EVALUATOR_ENTRY.md) for its hash and request format. One
[executable test](../../../tests/bootstrap/interpreted/omega-executable/README.md)
appends its own diagnostic driver for private-frame tests instead.

When editing a file, update its length and SHA-256 in the manifest; add or
remove rows explicitly when changing files. Update test hashes only after
reviewing the semantic change and rebuilt receipt.

Compiler source is a bounded window over existing Delta `Bytes`, not a copied
byte tree. `epsilon_source_view` validates the start offset and length against
the backing sequence; `epsilon_source_byte` requires a validated view and checks
its relative index before adding the origin. Out-of-bounds reads fail via normal
Delta `Bytes` checks without returning dummy bytes or exposing headers or stdin.
No new Delta or Gamma primitive is needed.

Raw-source entries wrap the full byte sequence and share the exact same checking
and execution logic as view-based entries. The framed driver slices out only the
source window; AST spans, checked facts, and error offsets stay source-relative.
Execution keeps that view for name lookups and string decoding, while Console
reads stdin starting right after the source window through the end of the
request, returning EOF at the end. Both entries validate source bounds before
creating the cursor. Output, decoded strings, and runtime views keep their
existing byte storage.

Runtime lookups use a read-only index built at entry, not a rewritten AST. Entry
constructs an immutable interval tree keyed by source start offset, caching each
branch's validated midpoint so lookups descend without recomputing division.
Each leaf stores separate ordered lists for locals, fields, callables, state
calls, transition subjects, and completed patterns, while existing helpers keep
exact kind/span matching and precedence. Grouped call heads normalize before
lookup; all other queries match exact targets. State lists keep both Complete
and Resolved rows, while pattern lists keep only Complete rows so incomplete
patterns cannot execute. Invocations share the tree without sharing locals or
roots. Invalid build inputs fall back to linear search over all six original
lists (including incomplete patterns). Sum coverage stays in the checking ledger
and is never queried at runtime. Building the tree allocates logarithmic paths
in Gamma's pair arena without changing profile limits. Each cached midpoint adds
one integer payload (one extra Gamma pair per reconstructed branch).

## Validation and completion

Call checking reuses the newest resolved-callable fact when its kind and start/
end span match the current call. Because children check first, receiver and
unqualified resolution prepend that exact row; a resolved callable head has no
value result, skipping a full-program ledger scan. Other call heads keep normal
value lookup and error order, with no new cache, index, or language change. The
[checking controls](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/checking/README.md)
test nested same-start calls, grouped/local value heads, and independent
argument errors.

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

[Implementation notes](implementation_notes.md) detail the checking and runtime
coverage and conformance plans. The executor handles unqualified calls, value
and resultless returns, effect-ordered expressions, record/array/sum value
copies, nested receiver places, and independent recursive call frames. Runtime
places track root ID plus checked field/index paths. Scope exit drops local
roots without reusing IDs while keeping roots referenced by views passed to the
next state. Views reference literal, live-place, or snapshot backing and are
never assignable; strings, slices, `.as_slice`, indexing, lengths, and all four
Console operations work. Sparse zero defaults avoid dense array allocation
without changing physical profile bounds. Record fields live in immutable AVL
trees keyed by checked declaration coordinates; writing an unchanged integer
reuses the root (even for sparse zero defaults) after checking place, range, and
index. Field projections accept only data-owned fields and pass owner start/end,
member start/end, and field type into runtime storage. Comparisons check member
coordinates then owner coordinates without unpacking AST nodes or comparing
strings; the checked ledger remains the source of truth, the type supplies zero
defaults, and root IDs separate instances. Carrying four coordinates and a type
instead of two AST pointers adds three Gamma pairs per new projection while
keeping existing nodes shared and adding no index or primitive. The
[complete-D comparison](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/omega-parser/README.md#field-identity-comparison)
measured 43.25% less wall time with 0.40% more pair allocations (customer-specific,
with concurrent-run caveats). The
[field controls](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/runtime-invariants/README.md)
test all four coordinates and reject invalid owners and sum cases. Arrays use an
immutable interval tree keyed by index: reads and writes touch at most 31
partitions regardless of populated elements, sharing untouched branches, with a
separate stack for parent reconstruction. The
[array-storage gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/array-storage/README.md)
tests fill/read workloads and malformed-path checks. Sum constructors,
first-case defaults, case transitions, and copied payload binders all execute;
the [immediate payload establishment rule](../LANGUAGE.md#epsilon-constructor-payload-establishment-order)
traps as `ByteRange` on an out-of-range byte payload before later arguments run,
preserving earlier output. Conformance tests and final D composition remain
tracked. The
[runtime-invariant controls](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/runtime-invariants/README.md)
test internal-failure checks with synthetic unchecked state; the
[source-window controls](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/source-views/README.md)
compare raw vs. windowed source handling, source-relative offsets, and
out-of-bounds failures. [LANGUAGE.md](../LANGUAGE.md) defines semantics;
remaining work is tracked in GitHub issues.
