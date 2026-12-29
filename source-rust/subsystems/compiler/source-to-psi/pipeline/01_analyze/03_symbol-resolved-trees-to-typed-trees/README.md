# Stage 03 · Symbol-resolved trees to typed trees

Stage 03 records builtin static operands and proof-only type references as canonical type IDs. This includes builtin arguments nested inside selected machine applications such as `selected<u64, 7>`. The type pool owns integer signs, widths and sized Boolean widths.

The typed table stores exact numerator and denominator pairs for unlanded decimal literals by expression slot. This includes mathematical clauses with no executable type.

Stage 03 records bare layout operands in `TypedSideTable::applied_call_argument` by call slot and ordinal. Explicit references retain their type-reference slots.

The [source driver](../../../driver/side_table_pipeline.rs) passes the
`ResolvedSyntaxProgram` from Stage 02 to `type_resolved_syntax_program`.
The result is a `TypedSyntaxProgram` containing the same syntax, dense
index and resolution table, plus a [typed side table](../../../representations/typed-trees/side_table.rs).
The driver reports typing diagnostics on refusal. Otherwise it passes those
four inputs to [Stage 04 preparation](../04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs).

## Entry points

[The crate root](src/lib.rs) exports the [side-table API](src/side_table/side_table.rs).
Choose the entry by what the caller owns.

| Caller | Entry | Result |
| --- | --- | --- |
| Driver moving a resolved program | `type_resolved_syntax_program` | `TypedSyntaxProgram` |
| Unit tests borrowing syntax, index and resolution | `type_resolved_syntax` | `TypedSideTable` |
| Package member description | `type_resolved_member_types` | `TypedMemberTypes` |

The first two entries check declarations before bodies. The member query
registers selected declarations and checks requested type references.
Executable builds still require the full check.

## Follow a field

1. [Declaration typing](src/side_table/declarations/declarations.rs) registers nominal
   types before `type_data_declaration` records members. Array extents use
   the symbols selected in Stage 02.
2. [Type references](src/side_table/declarations/type_references.rs) intern each layer of
   a field type. [Constant evaluation](src/side_table/expressions/const_eval.rs) and
   [generic substitution](src/side_table/declarations/generics.rs) handle lengths and
   applications.
3. [Member lookup](src/side_table/queries/member_lookup.rs) uses the receiver's
   declaration to find its field. [Expressions](src/side_table/expressions/expressions.rs)
   check the selected value at its destination. For example, a read through
   twelve nested fixed arrays needs twelve indices to produce a byte.

The [Omega stage](../../../../../../../source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/README.md)
also walks the field type to classify storage for
[per-value type packages](../../../../../../../wiki/spec/language/some_packages.md).
That walk lives in the Omega implementation.

## Follow a body

[Body typing](src/side_table/expressions/bodies.rs) sets up the machine and state context.
[Statements](src/side_table/expressions/statements.rs) check bindings, assignments,
patterns and transitions. [Calls](src/side_table/expressions/calls/calls.rs) select targets
using argument types and [conformance checks](src/side_table/declarations/conformance_checks.rs).
The typer stores one flat link per generic parameter, attached method and
public domain. The owning symbol or source selects the first and last rows.
Appending an interleaved owner preserves registration order. State signatures
share a parameter buffer and release their suffix after interning.

A body tile holds at most 4,096 resolved symbol IDs from one syntax page.
The typer checks roots in order so forward references see the complete declaration
table and diagnostics keep their source order. The tile bounds symbol scratch only.
A single machine can still span more than L2.

[Custody walks](src/side_table/queries/retained_custody.rs) keep one pending
operand inline and rewind the spill arena before the next walk. A
[domain query](src/side_table/expressions/binding_domains.rs) uses one epoch
across all casts and inferred constants in its chain.

The [refusal code](src/side_table/queries/refusals.rs) pairs failures with diagnostics.

[Stage tests](src/side_table/tests.rs) exercise the parser, resolver and typer
together. Run them with
`mbx test --release --locked -p symbol-resolved-trees-to-typed-trees --lib`.
