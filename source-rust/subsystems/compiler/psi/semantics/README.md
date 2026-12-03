# Psi semantics

The source checker, interpreter and native compiler must agree on the meaning of a [Psi program](../psi.rs). The [shared judgments](src/lib.rs) read its operations, types and declarations to answer questions about calls, references, completion and storage.

- The [predicate evaluator](closed-predicates/closed_predicates.rs) evaluates a closed predicate on concrete operands. Its numeric rules come from the [language's numeric laws](../../foundation/numerics/README.md).
- [Content conservation](src/structural/content_transformations/content_transformations.rs) matches a provider's declared content equation, proves each machine's own equation on its normal returns, and checks the inputs and results recorded at boundary calls.
- [Theorem citations](src/proofs/theorems/theorems.rs) can use a resultless machine that computes total scalar arguments for empty, effect-free lemmas. Forward control flow and passive cleanup establish that it returns. The saved proof still establishes the declaration’s complete implication for its bound inputs.
- [Proof checking](proofs/README.md) checks explicit certificates and their premises.
- [Storage bounds](storage-bounds/) compose activation requirements. [Default integer layouts](default-integer-layouts/default_integer_layouts.rs) give standalone integers and record fields their conventional storage geometry.
- [Synchronization](src/storage/synchronization/synchronization.rs) derives atomic retry conditions from machine bodies and checks calls on private storage using the selected entry’s scalar requirements.
- [Work accounting](work/) assigns costs to executed operations and taken edges.
- [Module analyses](src/supply/module_analyses/module_analyses.rs) are the one per-module entry point. `ModuleAnalyses::new` builds a module's machine lookup, type index and descriptor rows once, so later closures over the same module reuse them. A closure that reaches a dynamic call still gets rows adapted against that closure alone. The bundle also keeps the borrowed-storage callee summaries, call fences and type permissions that every affine walk from `ModuleAnalyses::affine` and every `reference_ends::candidates_in` shares, so a caller holds no separate summary table. `MachineAffine::new` walks one machine alone. The remaining free `terminal_*graph*` functions build a bundle for one closure; they stay only while the wire, interpreter and native callers still use them.

[Execution inputs](../execution-inputs/) check the concrete layouts, providers, memory and scalar observations supplied for an execution.
