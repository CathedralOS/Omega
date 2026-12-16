# Following the contents of a descriptor

Start with [analysis](analysis) for the effects of a call or a stored
result. [Terminal flow](terminal-flow) covers individual operations,
calls and borrows. The [engine](engine/engine_dispatch.omg) handles
dispatch and joins.

| Question | Follow |
| --- | --- |
| Which slot does this read reach? | [Slot inventory](slot-inventory), [location map](location-map) and [storage resolution](storage-resolution) |
| What can a write replace? | [Content queries](contents-queries), [write destinations](state-write-frames) and [transfer policy](transfer/transfer_policy.omg) |
| Which alternatives survive a branch? | [Flow edges](flow-edge), [case sets](case-flow-core) and [case results](case-flow) |
| Which facts cross a machine boundary? | [State summaries](states-summaries) and [module summaries](summaries/module_summaries.omg) |

For the lifetime of the backing storage, follow [lifetimes](../lifetimes).
For workspace requirements, see [worker preparation](prepared-worker).

[Psi semantics](../../README.md) · [Rust dataflow](../../../../../../../source-rust/subsystems/compiler/psi/semantics/src/descriptors/dataflow/dataflow.rs)
