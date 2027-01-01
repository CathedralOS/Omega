# Typed trees

[Typing](../../driver/source_batch/stages/type_source_batch.omg) records decisions
for [preparation](../../driver/source_batch/stages/prepare_source_batch.omg) and
[lowering](../../driver/source_batch/stages/lower_source_batch.omg).
Start at the [typed syntax side table](type_records/type_system_indices/typed_syntax_side_table.omg)
if you have a syntax position.

- For a declaration, start with [boundary and numeric declarations](definitions/boundary_and_numeric_declarations).
- For an expression, follow [operand binding](expressions/operands/static_operand_binding), [primitive operators](expressions/operators/primitive_operators_and_visibility) or [native locators and spans](expressions/native_locators_and_expression_spans). [Selection](selection/selection_and_scoped_occurrences) records which occurrences survive.
- For storage and region scopes, follow [region scopes and projection](storage/region_scopes_and_projection).

[Source pipeline](../../README.md) · [Rust typed trees](../../../../../../source-rust/subsystems/compiler/source-to-psi/representations/typed-trees/typed_trees.rs)
