# From source to Psi

Start in the [project runner](../../../application/project_build/project_build.omg)
for a hosted build. It imports the [batch operations](driver/source_batch)
directly. A standalone parse enters [parse_text](source-syntax/source_syntax.omg)
and can stop after parsing. The [driver](driver/source_to_psi_driver/source_to_psi_driver.omg)
describes the wider compiler handoff.

| Follow the work | Read first | Follow the result |
| --- | --- | --- |
| Ingest files | [Parse selected files](driver/source_batch/parse_source_batch.omg), then [resolve names](driver/source_batch/resolve_source_batch.omg) | [Syntax](representations/syntax-trees) and [resolved trees](representations/symbol-resolved-trees) |
| Analyze a declaration | [Type](driver/source_batch/type_source_batch.omg) and [prepare](driver/source_batch/prepare_source_batch.omg) | [Typed trees](representations/typed-trees/README.md) and [prepared source](representations/prepared-source) |
| Lower a body | [Lower the batch](driver/source_batch/lower_source_batch.omg) | [Lowered program](representations/lowered-program/lowered_program_ir.omg) |
| Check and publish | [Check the lowered program](pipeline/03_check/06_lowered-program-to-checked-program/check_lowered.omg) | [Checked verdict](representations/checked-program/checked_program_verdict.omg) and [canonical publication](pipeline/03_check/07_checked-program-to-psi/publish_canonical_psiart.omg) |

For a change inside a stage, open [ingestion](pipeline/00_ingest),
[analysis](pipeline/01_analyze), [lowering](pipeline/02_lower) or
[checking](pipeline/03_check). The numbered directory names give the input
and output. [Compile-time invocations](compile_time_invocations/compile_time_invocations.omg)
handle demand for calls, constants and layouts.

[Compiler map](../README.md) · [Rust stages](../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/README.md)
