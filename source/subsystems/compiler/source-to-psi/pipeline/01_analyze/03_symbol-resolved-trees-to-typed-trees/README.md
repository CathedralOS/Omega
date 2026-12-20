# Stage 03 body typing

The [batch driver](../../../driver/source_batch/type_source_batch.omg) calls
[type_syntax.omg](type_syntax.omg) to check bodies against declaration signatures.
The [package entrypoints](type_syntax_entrypoints.omg) also use this interface.
All helpers below belong to the [same package](build.omg). They read frozen
syntax and record results and refusals in the shared typed side table.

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
