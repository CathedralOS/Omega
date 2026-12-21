# Compiler foundations

Start here for a fact shared by several [compiler stages](../README.md).
For an arena, diagnostic or byte codec, go up to the
[general foundations](../../../foundation). The [Rust packages](../../../../source-rust/subsystems/compiler/foundation/README.md)
use the same names for the shared concepts.

## Identify an input

| Question | First place to look |
| --- | --- |
| Which compiler produced this? | [Compiler fingerprint inputs](compiler-identity/compiler_identity.omg) |
| Which source and entry contract were used? | [Source provenance](source-provenance/source_provenance.omg) |
| Which symbol does the program name? | [Symbols](declaration-identity/symbol.omg) and [builtins](declaration-identity/builtin.omg) |
| May this package select the declaration? | [Direct permissions and custody](declaration-scope/declaration_scope.omg) |
| Where did the compiler check it? | [Check site](check-site/check_site.omg) |

## Follow a value

[Language vocabulary](language-core/core_vocabulary.omg) names operations.
[Region geometry](semantic-records/storage/region_geometry.omg) checks transfer widths,
relative offsets and bit ranges for Psi placements and interpreter access.
[Semantic records](semantic-records) carry scalar, proof and storage facts
between stages. For a number, follow [literal parsing](numeric-literals/numeric_literals.omg)
to [arithmetic](numerics/arithmetic.omg). For facts that propagate across
dependencies, follow [graph reachability](graphs/reach.omg).

## Follow a build

[Optimization choices](optimization-selections/selections.omg) and
[test selection](test-selection/selection.omg) describe requested work.
[Worker budgets](worker-budget/worker_budget.omg) bound parallel work.
[Measurements](measurements/compile_timings.omg) record time spent.
For a short output buffer, [output counts](checked-output/counts.omg)
distinguish the rows written from the total required.

[build.omg](build.omg) collects the foundation tests.
