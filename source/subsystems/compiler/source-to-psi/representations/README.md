# Data passed between source stages

Use the [pipeline map](../README.md) to change a transformation.
Use this catalog to change the data it reads or publishes.

| After | Records |
| --- | --- |
| File selection and lexing | [Files](source-files), [cursor](ingest.omg) and [tokens](tokens) |
| Parsing and resolution | [Syntax](syntax-trees), [resolved nodes](symbol-resolved-trees) and [symbol table](symbol-resolved-trees/symbol-table) |
| Typing and preparation | [Typed trees](typed-trees/README.md), [evaluation receipts](evaluation-receipts) and [prepared syntax](prepared-source/prepared_syntax_side_table.omg) |
| Lowering and checking | [Lowered program](lowered-program/lowered_program_ir.omg), [lowering output](lowered-source-publication) and [verdict](checked-program/checked_program_verdict.omg) |
| Target and provider selection | [Choices](provider-choice-inputs), [retained selections](retained-product-selections) and [published providers](published-target-providers) |
| Publication | [Source invocation](published-source-invocation) and [target program](published-target-program) |

[Package checks](validation) · [Rust representations](../../../../../source-rust/subsystems/compiler/source-to-psi/representations/README.md)
