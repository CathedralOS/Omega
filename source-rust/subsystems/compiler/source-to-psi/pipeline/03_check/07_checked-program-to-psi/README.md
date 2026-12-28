# 07 - Checked program to Psi

[Publication](src/production/accepted.rs) takes readiness service IDs,
native author records and calling relationship locations from the checked
program. The service ID selects the exact schema application and the callable
boundaries owned by that service. A missing or ambiguous schema is a refusal.
The driver retains source files for later inspection outside this stage.

Public contract: [Terminal Psi product](../../../../../../../wiki/spec/terminal-psi/product.md).

The [source driver](../../../driver/side_table_pipeline.rs) lowers the frozen
source, then passes that input to the lowered-form checker. The
[accepted-source factory](src/production/accepted.rs) receives the verdicts and source
correspondence of that one compilation. It publishes the module and its evidence, then binds the emitted Build request
rows and source-record correspondence to that code owner.
Its structural reading refuses unserved selection, query, native-formation and
filesystem constructs before publication loses their meaning.

When the driver releases its source trees, [AcceptedTerminalSummary](src/production/accepted.rs)
reads the checked module directly. It authenticates retained Core unsafe services
against their installed declarations, parent and revision, even when the producer
supplies no service mappings. The [Product driver](../../../driver/compile_product/compile_product.rs)
checks the resulting atoms against the subject's Build permissions.

When dependency admission has already encoded a checked program, an immediate deployment moves that same module into the published artifact with its canonical bytes. The [native driver](../../../../psi-to-code/driver/driver.rs) releases the decoded module after target planning. Portable exports keep just the wire image and compact publication facts. Both uses carry the same identity and proof seals.

For package review, the [lowered publication](../../../representations/lowered-source-publication/lowered_source_publication.rs)
keeps the source symbols of defined mathematical functions and non-assumed
laws with the primary form. The accepted source exposes these owners after the
whole judgment succeeds. [Callable review](../../../../build/planning/package_review/declaration_review/callables.rs)
can then distinguish a checked proof from a missing executable body.

For a call to a const-generic trait member, the entered body can be a
specialization of the selected implementation. Publication checks the exact body
named by the call and follows its recorded specialization back to the
implementation and entry selected by the conformance.

This factory does not supply missing source preparation or Build evaluation.
Nonempty stage 04 preparation and other unserved authority requests still
refuse with `no product route yet`. Publishing a separately served typed
frontier gives no default-Build or native capability beyond that product.

A Product can select `SparseConditionalConstantPropagation` through its ordinary
Build. The pass joins constants at executable predecessors and folds pure
Boolean negations and Boolean/integer comparisons. The lowered-form checker
judges the original whole program and the transformed one independently.
The portable artifact names the executed selection and both semantic identities.
An unimplemented selection refuses publication.

The old checked-source and Build-provider production request interfaces and the
checked-provider inventory reexport are removed, as are their lowering stage
and the Lowered Psi, optimization and publication wrappers. Missing
capabilities belong on the lowered-form route; no old checker supplies a
fallback artifact.

## Code map

[src/lib.rs](src/lib.rs) remains the public entrance. Its reexports keep callers
independent of these private implementation groups:

| Group | Responsibility |
| --- | --- |
| [Production](src/production/mod.rs) | Receive the checked source judgment, publish its code and evidence, retain custody, and authenticate compile-time invocation sites. Start at [accepted.rs](src/production/accepted.rs). |
| [Build](src/build/mod.rs) | Publish companion rows for accepted Build calls and identify the checked host receiver. [bindings.rs](src/build/bindings.rs) defines the retained records; [companions.rs](src/build/companions.rs) fills them. |
| [Source](src/source/mod.rs) | Retain source selections, publish one shared source artifact, issue entry metadata, and record the source's numeric review requirements. |
| [Provider supply](src/provider_supply/provider_supply.rs) | Close and publish the checked demand for a deployment target using the existing [provider choice inputs](../../../representations/provider-choice-inputs/provider_choice_inputs.rs). |

For compile-time calls, publication checks the generated caller against the emitted invocation
and issues the checked source site together with its executable. Receipt accounting verifies
execution, admission and arguments using this [published invocation](../../../representations/published-source-invocation/invocation.rs).

Selection checking and publication use the same source occurrences from the accepted judgment.
For a numeric cast, publication matches the sealed Core operation against both
carriers on the typed cast before recording the invocation.
The factory groups folded calls by emitted machine while preserving their order within each machine.
It also orders machine selections by operation so publication can look up the exact source expression.

For native compilation, stage 07 publishes the checked provider demand and completed Build bindings for the exact Psi manifest and deployment target. Native stage 00 verifies both before consuming the record. [Published target providers](../../../representations/published-target-providers/publication.rs)

Source publication binds no application roots and issues no entry receipt.
Native preparation [attaches application roots](../../../../psi/artifact/codec/entry_receipt/application.rs)
and checks the [entry receipt](../../../../psi/artifact/codec/entry_receipt/entry_receipt.rs)
against its own execution view.
