# Mark IV · Evidence-preserving compiler architecture

> **Experiment only. Do not merge.** Keep `work/docs-mark4-rfc` as a durable research branch. This draft PR is a discussion venue. Any production adoption requires a separate proposal and PR.

Investigators have full architectural freedom within the Omega-written compiler and these research documents. Replace the proposed design, change internal boundaries, discard assumptions, try competing implementations or show that the existing architecture wins. The scope, measured behavior, independent checks and unchanged Rust control make results comparable. Record any departure from current contracts as an experimental result. Never count a weakened check as a successful implementation.

**Draft request for comments.** A caller can appear safe if lowering never asks the checker to prove its precondition. A verifier can also count every emitted proof and still miss that omission. Can Omega expose this class of error at the first boundary where it occurs, at a cost we can afford?

Start with one imported function. Compile the same caller while its declaration is resident and after the loader evicts it. A reviewer supplies the expected contract independently. If preserving the existing summary fixes the problem, keep that small repair. A broader design earns its place only by addressing additional failures.

## Implementation scope

Prototype only in the Omega-written product compiler under `source/`. Pin the unchanged Rust compiler under `source-rust/` as a differential reference. Compare both to independently authored expectations. If Rust disagrees with the specification, record a separate reproducer and keep the baseline fixed. Defer any Rust backport to a separate decision after measurement.

## Decision requested

Should we invest in a shared mechanism for tracking identities and edits, keep the fixes inside individual stages, or reject the experiment? Please give a counterexample or a measurement that would change your recommendation. The [review guide](independent_review.md) includes separate assignments and a response template.

| Read | Question |
| --- | --- |
| [Architecture](architecture.md) | What crosses each boundary, and who owns it? |
| [Identity and correspondence](identity_and_correspondence.md) | When can two occurrences share a computation? |
| [Facts and obligations](facts_and_obligations.md) | How do we detect a check that never existed? |
| [Transformation semantics](transformation_semantics.md) | What must an edit preserve or regenerate? |
| [Representation lifetimes](representation_lifetimes.md) | What can we forget, and when? |
| [Experimental design](experimental_design.md) | How do we separate a better design from a local bug fix? |
| [Acceptance criteria](acceptance_criteria.md) | Which outcomes stop, narrow or advance the work? |
| [Independent review](independent_review.md) | Where do the 18 historical concerns fit? |
| [Phase 0 · Ground Truth](phase0/README.md) | What is actually reachable, compatible, stubbed, and live-reproduced today? ([interactive dashboard](phase0/dashboard.html)) |

The initial RFC changes documentation only. Experiments do not change the governing [language specification](../../../spec/) or authorize deployment. Production repairs and Linux self-host qualification can proceed independently.

The historical review examined [22f33e346292](https://github.com/CathedralOS/Omega/tree/22f33e3462920ac2ab6b4f7142966c58dfde15ad) and [subsequent changes](https://github.com/CathedralOS/Omega/compare/22f33e3462920ac2ab6b4f7142966c58dfde15ad...45aa44751674d3147939c47977bf8869ec1a56af). Its findings motivate tests. Reproduce each on a pinned candidate before calling it a current defect. No experiment results are claimed here.
