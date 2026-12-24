# Typed trees

[Typing](../../driver/source_batch/stages/type_source_batch.omg) records decisions
for [preparation](../../driver/source_batch/stages/prepare_source_batch.omg) and
[lowering](../../driver/source_batch/stages/lower_source_batch.omg).
Start at the [typed syntax side table](type_records/type_system_indices/typed_syntax_side_table.omg)
if you have a syntax position.

- For a declaration, start with [boundary and numeric declarations](definitions/boundary_and_numeric_declarations), [domain aliases](definitions/domains/domain_aliases.omg) or [machine parameters](definitions/machine_parameter_scope.omg).
- For an expression, follow [operand binding](expressions/operands/static_operand_binding), [primitive operators](expressions/operators/primitive_operators_and_visibility) or [calling conventions](callables/calling_vocabulary.omg). [Selection](selection) records which occurrences survive.
- For a constraint, follow [refinement checks](proofs/refinement_ceilings.omg), [service reach](services/service_reach.omg) or [storage identity](storage).

[Source pipeline](../../README.md) · [Rust typed trees](../../../../../../source-rust/subsystems/compiler/source-to-psi/representations/typed-trees/typed_trees.rs)
