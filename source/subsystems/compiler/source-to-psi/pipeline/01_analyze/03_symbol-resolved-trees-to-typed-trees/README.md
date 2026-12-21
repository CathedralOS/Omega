# Stage 03 · Symbol-resolved trees to typed trees

The [batch driver](../../../driver/source_batch/type_source_batch.omg) calls
[type_syntax.omg](type_syntax.omg) to check bodies against declaration signatures.
The [package entrypoints](type_syntax_entrypoints.omg) also use this interface.
All helpers below belong to the [same package](build.omg). They read frozen
syntax and record results and refusals in the shared typed side table.

## Follow a computed width

[Type declarations](types/type_declarations.omg) pass the argument of a closed
`bool<N>` to [closed extents](types/closed_extents.omg). The evaluator checks
exact unsigned arithmetic and records the type of each operator on that page.
The declaration interns the resulting positive width. Application publication
can then check every expression without re-evaluating the width.

## Follow a field

1. The [batch driver](../../../driver/source_batch/type_source_batch.omg) passes
   parsed roots and the resolved symbol table to `type_resolved_file`. It seeds
   aliases before checking data members, machine signatures and bodies.
2. [`type_data_definition`](types/type_declarations.omg) lowers each field type
   and binds its symbol. [`compute_type_storage_usage`](types/type_packages_and_borrows.omg)
   reads the interned type chain. [Storage rules](declarations/package_fields/package_fields.omg)
   distinguish inline layout, unsized elements and owned state.
3. `validate_and_merge_package_field_storage` records a refusal at the field or
   updates the owner's storage class. [Preparation](../../../driver/source_batch/prepare_source_batch.omg)
   reads the resulting typed table alongside the original roots and resolved symbols.

See the [Rust stage](../../../../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/README.md)
for the corresponding declaration and body checks.

## Follow a body

1. The [work stack](expressions/work_stack.omg) queues statements and operands.
   The [worklist](expressions/statement_and_expression_worklist.omg) expands them,
   checks statements and transitions, and schedules pending constants.
2. [Expression finishing](expressions/finish_expression.omg) reads the completed
   operands through [expression queries](expressions/expression_queries.omg).
   It dispatches to [member lookup](expressions/member_resolution.omg),
   [overload and argument checks](expressions/call_resolution.omg) and
   [Build selections](expressions/build_selections.omg).
3. Follow the receiving type through [destinations](types/value_destinations.omg),
   [type compatibility](types/type_compatibility.omg),
   [record fields](types/record_fields.omg) and
   [pattern checks](expressions/pattern_checks.omg).
4. [Bindings and casts](types/domain_bindings_and_casts.omg) track domains.
   Expressions and [contract facts](declarations/contract_facts.omg) share
   [membership selection](types/domain_membership.omg). Contracts also
   check [proof applications](declarations/proof_applications.omg).

Run the [typing tests](type_syntax_test.omg) with `omega run --tests build.omg`
from this directory.

## Integer policy identity

The typed result retains its domain symbol. The authenticated numeric policy declaration supplies the arithmetic tag in `DomainPredicate`. Operator selection checks each operand before specialization. A shift count has its own carrier and domain.
