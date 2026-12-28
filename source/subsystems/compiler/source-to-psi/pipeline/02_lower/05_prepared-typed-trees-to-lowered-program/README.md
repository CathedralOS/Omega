# Lowering prepared typed trees

## Stage 05 entry and result

Start at `summarize_with_scratch` in the [batch driver](../../../driver/source_batch/stages/lower_source_batch.omg).
A caller can precede its callee, so the driver first collects record layouts,
then visits each prepared specialization in declaration order. Each body
contributes its signature, contracts, local and block ranges, call edges,
returned borrow origin and callback targets. Stage 05 clears instructions,
operands and operation origins before visiting the next specialization.

[Freezing type facts](lower/freeze_types.omg) copies the active symbol and type rows once, before the first body summary. Closed generic boundary applications append after the frozen typed prefix and receive their final IDs on first use. The checker receives the same dense IDs as the instruction stream. Array expressions lose their page handles and remain deferred, so they cannot prove concrete bounds.

Each specialization reuses the [expression map](lower/lower_syntax.omg). A directory over groups of 256 syntax handles allocates leaves for the groups that the current instance touches. Starting a new instance advances the epoch and recycles the directory and leaves. A late body can use a high syntax handle without allocating all earlier handles.

The [lowerer](lower/lower_syntax.omg) finishes the
[call graph and service ceilings](service_ceilings.omg) from the retained
edges and native borrow masks. With forward calls resolved, the driver calls
`lower_wave_with_scratch` for each contiguous range. A page and declaration
index select each body directly. The same lowerer emits its SSA instructions
again because the summary pass discarded them before callee facts were
available. Emission verifies local identities, block counts, literal ranges
and operand counts against the summary.

Machine, local and block handles stay global. Instruction, argument and origin
handles restart in each wave. [Local store indexing](../../../representations/lowered-program/lowered_program_ir.omg)
visits only the active range. A second store in any branch makes that local
ambiguous. Only `ModuleResult::Complete` hands the wave to Stage 06.
Inspection callers can request one range spanning all bodies.

Whole modules include boundary traits declared at the root. An installed
policy projects a callable from a larger module, so `finish_callable_projection`
starts with its requirements, reach rows, entry rows and boundary calls.
Both paths expand service parents before checking ceilings.

A page refusal identifies its file. A program refusal carries the
finalization error without attributing it to the last file visited.
`Capacity` reports a storage limit. The driver discards any partially
lowered rows before returning a failed pass to the caller.

See the [Rust Stage 05 entry](../../../../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/README.md#entry-and-result)
for the corresponding side tables and return type.

## Storage readers

The [array storage reader](read/storage/array_storage/argument_types.omg)
checks forwarded extents. Links marked Mark 3 document the original
algorithm for comparison.

## Layout queries

For a [prepared layout query](../../01_analyze/04_typed-trees-to-prepared-typed-trees/README.md#layout-queries),
lowering substitutes the type at the selected static argument index and
emits `OP_SIZE_OF` or `OP_ALIGN_OF`. A missing type stops lowering.
The [checker](../../03_check/06_lowered-program-to-checked-program/README.md#layout-queries)
derives the range from the resulting type.

## Recursive calls

[Ranking inputs](read/proofs/ranking_inputs.omg) retain the termination opt-out and the
parameter local selected by a direct natural or slice length ranking for
each specialization. A built-in `length` read retains its receiver's identity.
For `Nat::BoundedDistance`, keep both the cursor and the selected endpoint.
A fixed endpoint retains its value. A length endpoint retains the collection parameter.
The [lowered checker](../../03_check/06_lowered-program-to-checked-program/invocations/call_progress.omg)
uses that local to compare the callee's argument with the caller's rank.
Computed rankings and custom views do not supply a direct parameter identity.

## Scalar entry conditions

Before lowering clauses, the batch driver collects
[predicate summaries](read/proofs/predicate_summaries.omg) from single-parameter
machines. A Boolean parameter returned directly or negated records the value
the caller must supply. Contract lowering looks up that summary by the resolved
callee and applies it to the actual argument. Guarded exits and overloaded
operators leave the obligation for the checker.

[Contract lowering](read/proofs/parameter_bounds.omg) keeps the parameter
locals, field ordinals and comparison for each supported compound guard.
For a product plus an addend it also keeps the coefficient and the numeric
policy used by [expression lowering](lower/lower_syntax.omg). A pair of
upper bounds joined by `||` stays together. A payload equality belongs to
its selected case. Any unrecognized part leaves a residual obligation.

[Stage 06](../../03_check/06_lowered-program-to-checked-program/README.md#scalar-entry-conditions)
substitutes actual arguments at each call before using the condition in
the callee.

## Dispatch guards

[Match rows](read/coverage/match_rows.omg) keep each written guard for execution. For a subjectless transition, [coverage subjects](read/coverage/coverage_subjects.omg) identifies Boolean tests and complementary comparisons by their operands. The [finite matrix](read/coverage/finite_coverage.omg) can then cover both outcomes of the same read. A field uses its selected declaration and receiver. An indexed read also needs the same index. An opaque guard can change storage, so later reads use fresh axes.

[Integer guard coverage](read/coverage/parameter_order.omg) applies to both subjectless `match` expressions and `transition` statements. The pending proof keeps the dispatch so it can read the same guards from the correct syntax page when the machine's entry contracts are available. For two immutable integer parameters, the guards must cover every ordering those contracts allow. A failed comparison against a constant narrows the remaining interval of the same immutable input. An equality can remove an endpoint once earlier misses expose it. For example, `end > 0` and `end == 0` cover every `u64`. A signed input also needs coverage for negative values or an entry bound that excludes them.

For a sparse set such as `requires step == 1 || step == 4 || step == 16`, the interval from 1 to 16 includes values the contract excludes. Stage 05 checks each admitted point against the written guards of the same immutable parameter. Both sides of `||` must establish coverage. Either side of `&&` can establish it independently. The proof uses the current machine’s typed requirements and leaves all caller obligations in place.

[Record field conditions](read/coverage/field_conditions.omg) contribute one matrix axis per captured component and resolved field. A row constrains all of its tested fields together. Binding a field leaves that axis free. The original condition still runs on the saved subject, and an additional unproved guard prevents that row from establishing coverage.

## Fixed array values

The [signature reader (Mark 3)](../../../../../../../__recycling/mark3/source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/index.omg) records a concrete array's element type and count. Streamed signatures keep builtin element IDs directly. Record elements use a name in the declaring package and file. The loader resolves that name in the receiving arena for both parameters and results.

[Array bindings (Mark 3)](../../../../../../../__recycling/mark3/source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/block_bindings.omg) and [call arguments (Mark 3)](../../../../../../../__recycling/mark3/source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower_leaf_path.omg) use [the value's producer (Mark 3)](../../../../../../../__recycling/mark3/source/subsystems/compiler/psi/psi.omg) to recover that shape. A read or move takes its shape from the source place. A call takes it from the callee's result. Domain changes preserve the underlying shape. A generic binding can need substitution before its result type is known.

[Machine bodies (Mark 3)](../../../../../../../__recycling/mark3/source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower_stmts.omg) and [match arms (Mark 3)](../../../../../../../__recycling/mark3/source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower_match_block.omg) evaluate initializers with their own expression cursors. Both pass the result to the same binding code before publishing the name. For a literal, the binding code checks each element and its delimiter and writes the element at the destination stride.

## Projected writes

The source driver prepares a write footprint when a call forwards one whole mutable record parameter. [Projected writes (Mark 3)](../../../../../../../__recycling/mark3/source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/projected_writes.omg) classifies lowered operations. A direct scalar store covers its carrier bytes. An indexed store covers all possible elements in the lowered projection.

Forwarding preserves byte offsets. The union of writes in every reachable body is the root's write footprint even when calls form cycles. Publish only after covering the entire reachable graph. An unsupported write, an unclassified argument or an exhausted worklist leaves the projection opaque.

The projection covers flat, non-overlapping records up to 64 bytes and 16 slots. Each scalar slot uses its resolved offset and width. Array slots and unsupported layouts cannot retain facts through this mechanism. A worklist can hold 32 reachable declarations. Calls with a previously closed projection intersect their retained masks.

The [checker](../../03_check/06_lowered-program-to-checked-program/README.md) still checks each body separately.

## Unsigned result promises

[Contract lowering](read/proofs/parameter_bounds.omg) intersects comparisons against prepared unsigned constants. A parameter's entry interval comes from `requires`. An `ensures` clause instead constrains the machine's result on normal exits. Only the resolved return subject can narrow this interval. A parameter named `result` keeps its own identity. Unsupported or contradictory guarantees leave an outstanding obligation for [return checking](../../03_check/06_lowered-program-to-checked-program/README.md#unsigned-result-promises).

## Integer policy lowering

After substitution, `lower_type` reads the carrier and arithmetic tag from the typed result and its domain declaration. Selected operators lower as calls. A written suffix applies only to its primitive instruction.

[Publication facts](../../../representations/lowered-program/publication_facts.omg) retain declaration roles, provider origins, name bytes and boundary signatures. The resolver interns the Build vocabulary. Lowering binds those IDs to the installed owner and records the operation and field roles before syntax pages are released.
