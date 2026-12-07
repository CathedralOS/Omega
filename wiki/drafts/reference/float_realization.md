# Floating-point realization

[Numeric semantics](../../spec/language/numeric_values.md#floating-formats-and-operations)
defines the required behavior. This note tracks current backend coverage and
limits, not alternate semantics; delete it once backend crate docs or the task
board own each boundary below.

## Selected plans and target features

Core [float requirements](../../../source/library/core/float/float_operations.omg)
have native implementations for arithmetic, comparison, classification,
conversion, square root, min/max, negate, and multiply-then-add. Directed
add, subtract, multiply, divide, and square root work on all four native
profiles, and AArch64 also supports nearest and directed FMA. Each directed op
saves and restores rounding controls around that single instruction — Omega has
no ambient rounding-mode changes.

Generic x86-64 stays on baseline SSE2. Opting into `AvxFma3` ties one exact
profile and AVX+FMA3 requirement to normal runtime lowering, emitting
`VFMADD213SS`/`VFMADD213SD`. Cancellation tests separate fused single rounding
from multiply-then-add; encoding checks alone never prove hardware execution.
Host execution and removing the old FMA image-tracking path belong to
**X86-FMA-PROVIDER-TRANSPORT** in [TASKS.md](../../../TASKS.md).

[x86_fma_plan_association.rs](../../../omega-rust/omega/compilation/realization/provider-planning/src/x86_fma_plan_association/mod.rs)
binds the selected `ProviderPlan`, intrinsic provenance, exact requirement,
format/slot, and profile. Repeated uses can share the association while keeping
distinct operation sites. Non-x86 targets, other profiles, wrong formats, and
plain multiply-then-add cannot reuse FMA admission.

## Operation and control custody

Normal comparisons and floating `match` arms share one Terminal
`IeeeFloatCompare` op with six relations. The scalar graph evaluates the subject
and each reached pattern once, carrying arm IDs and the selected provider
alongside the op. Canonical verification and the Terminal interpreter handle
both formats, including NaNs and signed zeros. Native lowering carries the same
comparison through Abstract, Target, and Legalized ops, keeping exact operation
IDs into instruction selection and physical byte-range tracking. Inspect the
portable form with:

```text
mbx run -p omega -- psi inspect --machine choose --target macos_arm64 tests/omega/pass/expressions/match_float_patterns/main.omg
```

That fixture exposes `Main::main` while keeping `choose` and `identity` callable
with runtime arguments. Its exit-70 oracle checks first-match order, second-arm
matching, fallback, and signed-zero equality:

```text
python tools/corpus_gate.py --native --filter expressions/match_float_patterns
```

Native comparison lowering orders IEEE bit patterns as signed/unsigned integers,
explicitly excluding both NaN ranges and equating `-0.0` with `+0.0` (never
treating IEEE equality as mathematical equality). Using integer ops avoids
ambient FP flags such as flush-to-zero on subnormals. This favors correctness
over instruction count; direct ISA float compares can replace it later only if
they preserve NaN, signed-zero, control-state, and byte-replay rules.

The checked-source interpreter runs target-neutral comparisons recorded by
dispatch after checking the intrinsic plan, matching each record to its root,
arm, operands, requirement, and selected plan and evaluating via
`FloatSemantics` without rebuilding source expressions or re-evaluating
operands. Unsettled checked source stays rejected, and wildcard-only matches
invoke no equality. Crash-qualified equality and checked-adapter `match`
execution remain separate work.

Float call/return ABIs and block arguments use the normal scalar graph with
float register views at calls and raw-bit local copies. Provider selection alone
never proves execution: both direct and retained native entry paths bind each
comparison site to its selected intrinsic and carry boundary coverage through
publication (the older receipt-coupled ProgramEntry API still rejects comparison
tracking it cannot consume). Physical comparison ranges cover every attributed
instruction and replayed spill gap without swallowing unrelated ops or edges,
and match across machine, object, and image bytes. Internal AAPCS64 layout does
not claim Darwin C's differently packed stack arguments.

FMA uses the ordinary operation, regalloc, and emission pipeline with the
admitted provider in the selected plan. The
[numeric realization contract](../../spec/language/numeric_values.md#target-realization-and-control-state)
forbids a separate FMA image ledger or emission replay — do not extend the old
constant-operand records to runtime operands. Canonical FP controls and
foreign-call save/restore remain mandatory; encoding and execution tests check
the emitted instructions and single-rounding results directly.

Returning foreign calls save full MXCSR or AArch64 FPCR before argument setup
and restore it after stack cleanup, before normalizing scalar results.
Sequential calls can share an aligned stack slot while keeping distinct
instruction intervals; AArch64 uses an 8-byte slot with `MRS`/`STR` and
`LDR`/`MSR`. Direct syscalls skip this wrapper. Callback FP-control
canonicalization and restoration remain separate work, and calling-policy
predicates alone do not prove execution.

## Differential coverage

Only running on a matching host counts as native execution evidence — building
reproducible ELF or PE/COFF images does not. Broader control flow, callbacks,
and software or feature-gated float paths each need their own end-to-end tests.
