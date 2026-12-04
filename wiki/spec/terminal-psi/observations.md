# Terminal observations

[Portable product](product.md) | [Boundary realization](boundary_calls.md)

[Calls and outcomes](calls_and_outcomes.md) defines completion, cleanup, suspension, and crash behavior; this page defines their observation profile.

## Meaning of a profile

`TerminalTraceV1` is a static observer reconstructed from the canonical module, not a log filled in at runtime. Every execution has one maximal semantic trace, and a certificate proves refinement under that reconstructed profile. Matching profile identities show only that two checks used the same observer — never that two programs behave alike without a subject-bound refinement proof.

The ordered, termination-sensitive trace domain is:

```text
ExternalEvent* Return(exact semantic value)
ExternalEvent* Crash(Trap | Abort)
ExternalEvent* ExternalTerminate(effect identity, exact semantic arguments)
infinite maximal execution, represented by its finite observable prefixes
```

Unit return carries no value and is distinct from every other outcome. Silent nontermination and infinite event emission are both divergence, which a step simulation can preserve without proving termination. Missing ranking evidence, unknown analysis outcomes, and lack of a finite work bound create no execution outcome or observation row.

## Reconstructed rows

The profile binds seven groups in fixed order:

1. Domain tag, schema version, Terminal vocabulary, and exact module commitment.
2. One mandatory root row: entry, ordered scalar/structural input schemas, and Unit/scalar/structural result-comparison schema.
3. Crash sites ordered by machine, block, and edge, with exact closed cause.
4. Boundary crash sites ordered by machine, block, operation, and cause: every declared route of every `BoundaryCall` keeps its calling operation, the boundary's public identity, and the declaration's route bucket. Route guards use the boundary's scalar-formal telescope and are evaluated by simultaneous positional substitution of the call's arguments, never caller value identities.
5. Operation crash sites ordered by machine, block, and operation, with exact cause (`Trap`, fixed by the policy) and a closed failure denotation. `TrappingInteger` records the primitive, result carrier, and operand carrier (right operand for arithmetic, count for shifts, source for conversions). A trapping `FloatResultPolicy` records the raw result's IEEE format, failing on any NaN or infinity, including propagated ones. Saturation has no crash row; invalid arithmetic and division by signed zero keep their non-finite result instead of trapping.
6. Ordinary external-event sites ordered by machine, block, and operation, with event kind, public boundary/service identity, ordered argument schemas, and result schema.
7. Terminal-external sites with exact site, public effect identity, and argument schemas.

The canonical encoding starts with `omega.terminal.observation-profile.v2` and schema version 2; revision 2 appended group 5, so a revision-1 consumer rejects at the domain tag instead of misreading later groups. It uses fixed little-endian coordinates, length-prefixed canonical identities, and explicit row-group tags and counts (including an empty terminal-external group when none exists). Reject unknown schemas, vocabularies, tags, or classifications, malformed ordering, duplicate coordinates, missing or extra sites, zero module commitments, empty profiles, and trailing bytes. Inside group 5, denotation tags 1–8 keep the integer primitive and its two carriers byte-for-byte, and tag 9 carries the non-finite float rule and its IEEE format; older decoders reject tag 9 before reading an integer carrier, and no outer tag shifts existing rows.

A Trapping primitive is observed at its owning operation, not on a synthetic terminator edge or boundary identity: lowering it into a comparison, a `Conditional`, and a `Crash` terminator would erase its primitive denotation. Because a Terminal operation identity names one operation in one block, the same source operation under different guards yields distinct operations and distinct rows — keying the path condition just as edge identity does in group 3. The machine contract must cover the site with the same cause: directly for an unconditional bucket, or via pre-operation facts plus the operation's exact failure predicate for a guarded bucket. Facts that hold only on normal return cannot discharge that failure. The interpreter reports the crash with its current machine-local live claims as the frontier, just as for a boundary crash.

A float result adapter does not replace the arithmetic call. The original `BoundaryCall` keeps its invocation and event identity while the adapter reads its result once; trapping belongs to the adapter, not to an invented crash route on the arithmetic boundary.

A boundary crash is likewise observed at its calling operation, not on a fabricated terminator edge: each declared route of each `BoundaryCall` emits its own operation-level row carrying the boundary identity and exact route bucket. Observing the declared ceiling at the call site is not an execution outcome; the runtime trace and refinement join that substitute actual arguments into those guards remain separate layers, and interpreter support for tagged boundary crash sites does not establish them.

The consumer picks the typed schema and may keep an authenticated expected commitment. Checking derives the profile from the validated module and compares the full decoded result; the proof producer supplies neither site rows nor weakening flags. Cross-profile reuse requires a checked canonical forgetting projection, never simple profile equality.

Every ordinary `BoundaryCall` and direct semantic service operation such as `PortWrite` is an ordered external event. Every new operation must be classified explicitly as internal, ordinary external, or terminal-external under a known profile; default-pure and unknown classifications reject.

## Values and correspondence

Domain-qualified access keeps its normalized policy and governed subject through erasure and lowering. An observed field event joins a semantic member/path to an independently validated layout, backing receipt, operation, and lifetime; an access plan holds no layout. Default-unrestricted caller lists never make an unsupported operation pure or permitted. External, destructive, and atomic behavior and reach keep their event meaning under [domain access](../resources/access.md), even when source qualification is hidden. This retained identity requires no runtime permission table.

Static rows carry semantic types and comparison rules; runtime traces carry actual arguments, results, and return values in execution order. Machine, block, operation, and edge coordinates link proofs to execution and are not user-visible trace values unless another language rule exposes them.

Scalar comparison uses the exact verifier-derived Boolean, fixed-integer, binary32, or binary64 schema; malformed integers, type drift, and address-carrier schemas reject. Booleans and integers compare by exact value, while IEEE floats compare interchange bits (preserving signed zero and NaN payloads) rather than host float equality. Whole-root structural comparison requires exact type, complete canonical required qualifications, empty runtime paths, and complete opaque value identity. Projected qualifications and nested runtime-value comparison need additional support; a comparison helper neither builds a trace nor proves refinement.

A digest cannot silently stand in for semantic value equality; using it as a compact coordinate requires an explicit commitment/collision admission.

## Process exit observations

The [process-exit contract](../language/process_exit.md) defines the canonical core `ProcessExit` boundary-trait requirement, domain-bound authority, ordinary reach propagation, and non-crashing external terminal outcome. That canonical requirement owns its public effect identity across provider selection, with no separate effect name, completion keyword, or public bottom type.

Checking and Terminal declarations record an explicit closed completion kind: invoking it is a terminal transfer with exact arguments and no normal result or successor, never an ordinary Unit call. A helper that exits conditionally keeps its normal continuation when it returns. The static reach ceiling is neither a guaranteed exit nor a guard saying when exit runs. Providers and backends read the retained fact and never infer it from spelling, provider choice, or syscall.

The exit event preserves earlier ordered events and the exact semantic `i32` status; host status formatting cannot weaken argument comparison. Successful external termination establishes neither zero status nor cleanup or discharge of abandoned obligations. In the interpreter, exit ends only the simulated domain, not the embedding host. A native containment trap after a violated provider premise is never a permitted substitute terminal event.

Unsupported rows reject; never fabricate them from interpreter name matching or backend behavior. The [implementation task](../../../TASKS.md#process-exit-contract) owns the source-to-Terminal route.

## Other observation domains

Work exhaustion, evaluator timeouts, and incomplete producer/checker outcomes are consumer results, not Terminal program meaning. Compiler-product subjects add sealed inputs, source diagnostics, artifact bytes, and resource outcomes. Deployment separately admits the formal-target-to-silicon link. Neither accounting limits nor deployment evidence weakens the reusable trace.
