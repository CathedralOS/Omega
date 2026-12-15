# Lowering prepared typed trees

## Recursive calls

[Ranking inputs](ranking_inputs.omg) retain the termination opt-out and the
parameter local selected by a direct natural or slice length ranking for
each specialization. A built-in `length` read retains its receiver's identity.
The [lowered checker](../../03_check/06_lowered-program-to-checked-program/call_progress.omg)
uses that local to compare the callee's argument with the caller's rank.
Computed rankings and custom views do not supply a direct parameter identity.

## Terminal guards

[Match rows](match_rows.omg) keep each written guard for execution. For a subjectless transition, [coverage subjects](coverage_subjects.omg) identifies Boolean tests and complementary comparisons by their operands. The [finite matrix](finite_coverage.omg) can then cover both outcomes of the same read. A field uses its selected declaration and receiver. An indexed read also needs the same index. An opaque guard can change storage, so later reads use fresh axes.

## Fixed array values

The [signature reader](../../00_ingest/01_tokens-to-syntax-trees/index.omg) records a concrete array's element type and count. Streamed signatures keep builtin element IDs directly. Record elements use a name in the declaring package and file. The loader resolves that name in the receiving arena for both parameters and results.

[Array bindings](block_bindings.omg) and [call arguments](lower_leaf_path.omg) use [the value's producer](../../../../psi/psi.omg) to recover that shape. A read or move takes its shape from the source place. A call takes it from the callee's result. Domain changes preserve the underlying shape. A generic binding can need substitution before its result type is known.

[Machine bodies](lower_stmts.omg) and [match arms](lower_match_block.omg) evaluate initializers with their own expression cursors. Both pass the result to the same binding code before publishing the name. For a literal, the binding code checks each element and its delimiter and writes the element at the destination stride.

## Projected writes

The source driver prepares a write footprint when a call forwards one whole mutable record parameter. [Projected writes](projected_writes.omg) classifies lowered operations. A direct scalar store covers its carrier bytes. An indexed store covers all possible elements in the lowered projection.

Forwarding preserves byte offsets. The union of writes in every reachable body is the root's write footprint even when calls form cycles. Publish only after covering the entire reachable graph. An unsupported write, an unclassified argument or an exhausted worklist leaves the projection opaque.

The projection covers flat, non-overlapping records up to 64 bytes and 16 slots. Each scalar slot uses its resolved offset and width. Array slots and unsupported layouts cannot retain facts through this mechanism. A worklist can hold 32 reachable declarations. Calls with a previously closed projection intersect their retained masks.

The [checker](../../03_check/06_lowered-program-to-checked-program/README.md) still checks each body separately.

## Unsigned result promises

[Contract lowering](parameter_bounds.omg) intersects comparisons against prepared unsigned constants. A parameter's entry interval comes from `requires`. An `ensures` clause instead constrains the machine's result on normal exits. Only the resolved return subject can narrow this interval. A parameter named `result` keeps its own identity. Unsupported or contradictory guarantees leave an outstanding obligation for [return checking](../../03_check/06_lowered-program-to-checked-program/README.md#unsigned-result-promises).
