# From source to Psi

Start in the [project runner](../../../application/project_build/project_build.omg)
for a hosted build. It imports the [batch operations](driver/source_batch)
directly. A standalone parse enters [parse_text](source-syntax/source_syntax.omg)
and can stop after parsing.

The [batch driver](driver/source_batch/program_waves.omg) and the
[single-file compiler](source_to_psi_envelope.omg) share the same
[wave boundaries](driver/source_batch/wave_publication.omg). Stage 05
first records declarations and cross-machine facts one body at a time.
It then lowers up to 256 machines from the prepared pages into reusable
instruction storage. Stage 06 checks the live range and carries forward
only the evidence needed for later calls and final admission. Stage 07
encodes that range into Format 330 columns before the next range reuses
its slots. A refusal at any point prevents publication.

For a prior artifact, [portable Psi](../psi/proof_reuse.omg) validates its
ledger and identifies machines that need checking. [Stage 06](pipeline/03_check/06_lowered-program-to-checked-program/discharge/ledger.omg)
applies the check mode and verifies candidate seals against live hypotheses.
The [interoperability test](../../../../tests/compiler/publication/ledger_interop_test.omg)
exercises both sides with saved artifacts.

For a standalone application, `publish_checked_application` selects an entry
from the retained columns and writes the Psi artifact into the caller's buffer. The
[application value checks](driver/source_batch/entry/application_values.omg)
describe the supported operands, locals and results. They read the type
table without changing it. Stage 07 emits the corresponding carriers.

The [entry tests](driver/source_batch/tests/entry) exercise the Build
receiver, root bindings and retained programs. The [entry contracts](driver/compile_product/entries/entry_targets_and_contracts)
check target ownership and slot selection.

| Follow the work | Read first | Follow the result |
| --- | --- | --- |
| Ingest files | [Parse selected files](driver/source_batch/stages/parse_source_batch.omg), then [resolve names](driver/source_batch/stages/resolve_source_batch.omg) | [Syntax](representations/syntax-trees) and [resolved trees](representations/symbol-resolved-trees) |
| Analyze a declaration | [Type](driver/source_batch/stages/type_source_batch.omg) via [body typing](pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/README.md) and [prepare](driver/source_batch/stages/prepare_source_batch.omg) | [Typed trees](representations/typed-trees/README.md) and [prepared source](representations/prepared-source) |
| Lower a body | [Lower the batch](driver/source_batch/stages/lower_source_batch.omg) | [Lowered program](representations/lowered-program/lowered_program_ir.omg) |
| Check and publish | [Check the lowered program](pipeline/03_check/06_lowered-program-to-checked-program/check_lowered.omg) | [Checked verdict](representations/checked-program/checked_program_verdict.omg) and [canonical publication](pipeline/03_check/07_checked-program-to-psi/publish_canonical_psiart.omg) |

To reproduce a failure across stages, open the [batch driver tests](driver/source_batch/tests).
[Symbol resolution](driver/source_batch/tests/resolution/symbol_resolution_pipeline_test.omg)
checks the tables that typing consumes. [Pipeline resolution](driver/source_batch/tests/resolution/resolve_pipeline_test.omg)
follows the program through lowering and checking. The [package plan](build.omg)
registers both groups. To select just the binding tests, pass
`--group driver::source_batch::tests::resolution::SymbolResolutionTests::run`
to `omega run --tests` with this package plan.

For a change inside a stage, open [ingestion](pipeline/00_ingest),
[analysis](pipeline/01_analyze), [lowering](pipeline/02_lower) or
[checking](pipeline/03_check). The numbered directory names give the input
and output. [Compile-time invocations](compile_time_invocations/compile_time_invocations.omg)
handle demand for calls, constants and layouts.

[Compiler map](../README.md) · [Rust stages](../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/README.md)
