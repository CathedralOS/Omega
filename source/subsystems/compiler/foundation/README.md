# Compiler foundations

Start here for a fact shared by several [compiler stages](../README.md).
For an arena, diagnostic or byte codec, go up to the
[general foundations](../../../foundation). The [Rust packages](../../../../source-rust/subsystems/compiler/foundation/README.md)
use the same names for the shared concepts.

## Identify an input

| Question | First place to look |
| --- | --- |
| Which compiler produced this? | [Compiler fingerprint inputs](compiler-identity/compiler_identity.omg) |
| Which source and entry contract were used? | [Source provenance](source-provenance/source_provenance.omg) and [Source slab](source-slab/source_slab.omg) |
| Which symbol does the program name? | [Symbols](declaration-identity/symbol.omg) and [builtins](declaration-identity/builtin.omg) |
| May this package select the declaration? | [Direct permissions and custody](declaration-scope/declaration_scope.omg) |
| Where did the compiler check it? | [Check site](check-site/check_site.omg) |

## Follow a value

[Language vocabulary](language-core/core_vocabulary.omg) names operations.
[Region geometry](semantic-records/storage/region_geometry.omg) checks transfer widths,
relative offsets and bit ranges for Psi placements and interpreter access.
[Semantic records](semantic-records) carry scalar, proof and storage facts
between stages. For a number, follow [literal parsing](numeric-literals/numeric_literals.omg)
to [arithmetic](numerics/arithmetic.omg). The [numeric wire catalogue](../../../foundation/wire/numerics/intrinsics.omg)
owns the intrinsic signatures and encoding shared by the compiler, Psi and the
interpreter. For facts that propagate across
dependencies, follow [graph reachability](graphs/reach.omg).

For per-ID state, use a [bitset](dense/dense_bitset.omg) for membership or an
[epoch table](dense/epoch_table.omg) for values that reset between uses.
[Kind buckets](dense/kind_buckets.omg) group records by tag or edges by source.
[Proof waves](graphs/proof_dag_waves.omg) order a dependency graph so that
independent components can be proved in parallel and merged in one fixed order.

[Native binding rows](native_bindings.omg) borrow locator bytes from a compilation
or publication. [Build](../build/model/native_bindings.omg) checks the receipt.
[Selection](native_bindings/selection.omg) matches its target and service for
both native admission and the interpreter.

## Follow a build

[Optimization choices](optimization-selections/selections.omg) and
[test selection](test-selection/selection.omg) describe requested work.
[Worker budgets](worker-budget/worker_budget.omg) bound parallel work.
[Measurements](measurements/compile_timings.omg) record time spent.
For a short output buffer, [output counts](checked-output/counts.omg)
distinguish the rows written from the total required.

[build.omg](build.omg) collects the foundation tests.
