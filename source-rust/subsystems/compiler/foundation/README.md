# Compiler foundations

These crates supply the [compiler](../README.md) with shared definitions.
Start with the question that led here. The [Omega map](../../../../source/subsystems/compiler/foundation/README.md)
links to the corresponding packages and to the hosted test selector.

| Question | Follow in Rust |
| --- | --- |
| Which build and inputs? | [Compiler fingerprint](compiler-identity/identity.rs), [source provenance](source-provenance/source_provenance.rs) and [entry contract](source-provenance/entry_contract.rs) |
| Which declaration is visible? | [Symbol identity](declaration-identity/src/symbol.rs), [package scope](declaration-scope/declaration_scope.rs) and [custody](declaration-scope/custody.rs) |
| What crosses a stage boundary? | [Language operations](language-core/README.md), [shared records](semantic-records/src/lib.rs) and [check sites](check-site/check_site.rs) |
| How does a value propagate? | [Literal evaluation](numeric-literals/README.md), [arithmetic](numerics/README.md) or [graph reachability](graphs/src/reach.rs) |
| Which work runs and what did it cost? | [Optimization selections](optimization-selections/README.md), [worker budgets](worker-budget/README.md) and [measurements](measurements/README.md) |

For reusable containers and byte codecs, see the
[general foundations](../../../foundation). For a registered test,
follow [test planning](../build/planning/registered_tests/registered_tests.rs).
