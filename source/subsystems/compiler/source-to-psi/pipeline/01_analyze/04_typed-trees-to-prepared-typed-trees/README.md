# Preparing typed trees

[prepare_syntax.omg](prepare_syntax.omg) prepares constants, calls and
specializations in the [prepared side table](../../../representations/prepared-source/prepared_syntax_side_table.omg).
The [source batch driver](../../../driver/source_batch/stages/prepare_source_batch.omg)
prepares declarations before bodies. The [passes](passes/) directory groups
the individual operations by application, specialization, conformance, domain
and rewrite. Each test imports the pass it exercises.

## Static arguments

[Call preparation](prepare_syntax.omg) sends an inferred application to
[extract_inferred_arguments](static_arguments.omg) or asks
[infer_trailing_static_arguments](static_arguments.omg) to complete an
explicit prefix. Both convert checked types to the same specialization
keys. The latter walks corresponding formal and actual types in argument
order, returning the first unfilled position. The caller checks arity
before registering a specialization or deferring an open call.

## Layout queries

A call to the root `size_of` or `align_of` builtin has one static type
operand and no runtime arguments. Preparation checks the call and records
its operation and the one-based type argument index in `CallTarget::Layout`.
[Lowering](../../02_lower/05_prepared-typed-trees-to-lowered-program/README.md#layout-queries)
uses that target without looking up the name again.
