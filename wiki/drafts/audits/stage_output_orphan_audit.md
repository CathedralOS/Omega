# Stage-output orphan audit

Checks whether every public accessor on each compiler stage's output has an
external caller. Delete this audit once zero-reader accessors are removed or
explicitly kept by a representation-contract ruling.

## Accessor-reader catalog

Mechanical sweep of every `omega-rust/{psi,omega}/pipeline/*` stage output at
`9e1ff76efc`: for each stage's return type, list its `public` `&self` accessors
and find every external reader (`value.accessor(...)`, `value.field`, and
`Type::accessor`) across `omega-rust`, `tests`, and `tools`. An orphan is a
public read or constructor on a stage output with zero callers outside its own
crate; in-crate and test-only accessors are listed separately, not flagged.
Counts reflect `9e1ff76efc`, showing only output types that still exist at
their current paths.

## Catalog

| Output type | Defining crate | Self-accessors | External readers | Test-only | Zero external |
| --- | --- | --- | --- | --- | --- |
| `TokenStream` | psi/compilation/representations/tokens | 2 | 2 | 0 | 0 |
| `SyntaxTrees` | psi/compilation/representations/syntax-trees | 19 | 16 | 1 | 2 |
| `SymbolResolvedTrees` | psi/compilation/representations/symbol-resolved-trees | 43 | 40 | 2 | 1 |
| `SeededSymbolResolvedTrees` | psi/compilation/representations/symbol-resolved-trees | 4 | 2 | 0 | 2 |
| `ConstInitializerSelection` | psi/compilation/pipeline/02_syntax-trees-to-symbol-resolved-trees | 6 | 5 | 0 | 1 |
| `TypedTrees` | psi/compilation/representations/typed-trees | 162 | 145 | 8 | 9 |
| `CheckedCompilation` | omega/compilation/products | 57 | 49 | 8 | 0 |
| `AdmittedOptimizationArtifact` | omega/compilation/pipeline/00_terminal-psi-to-abstract-operations | 5 | 5 | 0 | 0 |
| `AdmittedNativeArtifact` | omega/compilation/pipeline/00_terminal-psi-to-abstract-operations | 6 | 4 | 2 | 0 |
| `AbstractOperationPlan` | omega/compilation/representations/abstract-operations | 0 | — | — | — |
| `ValidatedOptimizedAbstractPlan` | omega/compilation/pipeline/01_abstract-operations-to-abstract-operations | 18 | 16 | 2 | 0 |
| `TargetOperationPlan` | omega/compilation/representations/target-operations | 0 | — | — | — |
| `StagedOptimizedSelectedInstructions` | omega/compilation/pipeline/03_target-operations-to-selected-instructions | 9 | 8 | 0 | 0 |
| `SelectedInstructionOptimizationOutput` | omega/compilation/pipeline/04_selected-instructions-to-selected-instructions | 3 | 2 | 0 | 1 |
| `RetainedAllocation` | omega/compilation/pipeline/05_selected-instructions-to-register-homes | 8 | 8 | 0 | 0 |
| `StagedOptimizedPostAllocationMachinePlan` | omega/compilation/pipeline/06_register-homes-to-post-allocation-machine | 0 | — | — | — |
| `CanonicalTerminalArtifact` | psi/compilation/representations/terminal-psi/codec | 8 | 8 | 0 | 0 |
| `CompileReport` | omega/compilation/products | 37 | 30 | 4 | 2 |

Two types (`AbstractOperationPlan`, `TargetOperationPlan`) are moved whole into
the next stage or destructured directly, so they expose no accessors to audit.

## True orphan outputs (zero readers anywhere)

- `CompileReport::package_publication` — defined in
  `products/src/compilation_products.rs` with no callers; built but never read.
- `SyntaxTrees::snapshot_json_pretty` — pretty-printed sibling of test-only
  `snapshot_json`.
- `SymbolResolvedTrees::machine_ranking_view` — read only in-crate by test-only
  `snapshot_json`; nothing outside ranks machines.
- `ConstInitializerSelection::initializer_dependencies` — read only inside its
  own crate.

## Internally-routed channels (not orphans)

- `TypedTrees::{wire_field_fixed_array, wire_field_slice_element}` — internal
  helpers for `wire_schema_queries` beside `wire_members`.
- `TypedTrees::closed_integer_expression_value_in` — one in-crate caller.
- `SelectedInstructionOptimizationOutput` — one internal accessor; the other
  two pass the output downstream.

## Deliberate test-only surface (not orphans)

`{SyntaxTrees, SymbolResolvedTrees, TypedTrees}::snapshot_json`, `*_for_test`
helpers, `TypedTrees::machine_states_mut`, and
`AdmittedNativeArtifact::{into_optimization_artifact,
try_into_native_input}` exist deliberately for compiler tests, not as dead
outputs.

## Disposition

Most zero-reader methods live on `public` representation types (`typed-trees`,
`syntax-trees`, compile report). Deciding whether to prune them belongs to the
REPRESENTATION-OWNERSHIP / PIPELINE-OWNER-CONSOLIDATION cluster, not this audit.

## Residual risk

- Searching `name(...)` misses struct destructuring (`let Foo { field } = out`)
  and wrapper re-exports; flagged names were cross-checked against `Type::name`
  calls.
- Same-named methods on unrelated types in other crates can hide a dead method
  in a grep sweep (spot-checked flagged entries; none masked).
- This sweep checks accessor *methods* and `public` fields only, not whether
  downstream stages actually read *inside* a returned field — finding those
  data-depth orphans needs per-field tracing.
