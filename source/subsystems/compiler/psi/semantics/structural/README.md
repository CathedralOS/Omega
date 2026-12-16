# Structural values

For a field or subrange, start with [projections](projections).
[Qualifications](qualifications) determines which operations are
permitted. [Effects](effects) and [element effects](element-effects)
describe what those operations observe or change.

- For a write, follow [stores](store/structural_store.omg), [shared mutation](shared-mutation) or [zero initialization](zeroed-structural).
- For a move, follow [shape transfers](owned-shape-transfers), [ownership claims](owned-structure-claims), [partially moved values](partial-affine) and [cleanup](nominal-cleanup-and-carriers).
- For a proof about the result, follow [content transformations](content_transformations), [substitution](substitution) and its [clauses](substitution-clauses).

[Psi semantics](../README.md) · [Rust structural judgments](../../../../../../source-rust/subsystems/compiler/psi/semantics/src/structural/structural.rs)
