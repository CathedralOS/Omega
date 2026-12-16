# References across a call

Start with [origins](origins/reference_origins.omg) to determine which
storage a reference can denote. [Views](views/reference_views.omg) describes
the available access. [Storage geometry](storage-geometry) locates a region
within a value and [representation geometry](representation-geometry)
describes its representation.

| Question | Follow |
| --- | --- |
| Which input could supply this loan? | [Sources](loan-sources) and [choices](loan-choices) |
| Where could this result point? | [Call results](call-results), [returned addresses](returned-addresses) and [value identity](value-identity) |
| What remains live? | [Resident references](resident-references), [loans across suspension](suspension-loans) and [ends](ends) |
| What must hold on return? | [Completion](completion/reference_completion.omg) and its [index](completion/flat_completion_index.omg) |

[Psi semantics](../README.md) · [Rust references](../../../../../../source-rust/subsystems/compiler/psi/semantics/src/references/references.rs) · [Rust loan choices](../../../../../../source-rust/subsystems/compiler/psi/semantics/src/descriptors/descriptor_lifetimes/loan_choices.rs)
