# Preparing typed trees

[prepare_syntax.omg](prepare_syntax.omg) prepares constants, calls and
specializations in the [prepared side table](../../../representations/prepared-source/prepared_syntax_side_table.omg).
[typed_trees_to_prepared_typed_trees.omg](typed_trees_to_prepared_typed_trees.omg)
exposes the individual preparation passes.

## Layout queries

A call to the root `size_of` or `align_of` builtin has one static type
operand and no runtime arguments. Preparation checks the call and records
its operation and the one-based type argument index in `CallTarget::Layout`.
[Lowering](../../02_lower/05_prepared-typed-trees-to-lowered-program/README.md#layout-queries)
uses that target without looking up the name again.
