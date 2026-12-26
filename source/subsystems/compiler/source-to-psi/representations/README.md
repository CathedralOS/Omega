# Data passed between source stages

Use the [pipeline map](../README.md) to change a transformation.
Use this catalog to change the data it reads or publishes.

| After | Records |
| --- | --- |
| File selection and lexing | [Files](source-files), [cursor](tokens/ingest.omg) and [tokens](tokens) |
| Parsing and resolution | [Syntax](syntax-trees), [resolved nodes](symbol-resolved-trees) and [symbol table](symbol-resolved-trees/symbol-table) |
| Typing and preparation | [Typed trees](typed-trees/README.md) and [prepared syntax](prepared-source/prepared_syntax_side_table.omg) |
| Lowering and checking | [Lowered program](lowered-program/lowered_program_ir.omg) and [verdict](checked-program/checked_program_verdict.omg) |
| Target and provider selection | [Choices](provider-choice-inputs) and [published providers](published-target-providers) |

[Rust representations](../../../../../source-rust/subsystems/compiler/source-to-psi/representations/README.md)
