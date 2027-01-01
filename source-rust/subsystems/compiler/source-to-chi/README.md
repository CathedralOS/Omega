# Source to Psi

Start at [source_to_psi.rs](source_to_psi.rs) for the supported requests. The lowered-form checker decides acceptance. Eligible portable checks share the publication path with compilation so they can check provider and dependency requirements. A check with retained typing reuses that checkpoint. [driver.rs](driver/driver.rs) runs those steps and assembles the result for a deployment.

| Steps | Driver responsibility | Numbered transformation |
| --- | --- | --- |
| 00–01 | [Parse a source batch](driver/parse_source_batch/parse_source_batch.rs) in file order. Discovery retains headers, import spans and source bytes. Admission parses the selected files at their final coordinates. | [Lex](pipeline/00_ingest/00_source-files-to-tokens) and [parse](pipeline/00_ingest/01_tokens-to-syntax-trees) one file. |
| 02–03 | [Resolve and type](driver/side_table_pipeline/side_table_pipeline.rs) additive side-tables over frozen `SyntaxTrees`. A Build can query declarations and generated files can extend the same source identities. | [Name resolution](pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees) and [typing](pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees). |
| 04 | [Settle demanded source inputs](driver/preparation/prepare_typed_source.rs), including constant values and target layouts. | [Prepare side-tables](pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs) issues the snapshot accepted by lowering. |
| 05–06 | [Lower and judge](driver/compile_product/compile_product.rs) with its exact declarations and supplies. Ordinary Product compilation releases its frontend tables after lowering. | [Lower](pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs), then [check that lowering](pipeline/03_check/06_lowered-program-to-checked-program/src/publication/publication.rs). |
| 07 | Publish the accepted Product or Build invocation. | [Publication](pipeline/03_check/07_checked-program-to-psi/src/production/accepted.rs) uses the checked program. |

[Source syntax](source-syntax/) lets source-editing callers lex and parse one string without running later stages. Stage 01 itself parses tokens, including the statements and nested declarations of a machine body.

A source request can require more work while a stage is running.

- A [Build](driver/compile_build/compile_build.rs) can pause at an authored [dependency wait](../../../../wiki/spec/build/scoped_execution.md#checked-build-stages). The next interval receives the live values at that source occurrence and the declarations the Build has since acquired.
- A [Product](driver/compile_product/compile_product.rs) can discover a provider that needs another body judgment or a layout on a particular target. Its worklist closes when every chosen provider is present in the checked program.
- A [package review](driver/compile_product/selection/judge_product_roster.rs) requests checked issuance metadata for the subject's public Product domains. Preparation settles their access policies and those of inherited and aliased domains even when callers only pass values whole.
- A supplier's `Build::export_provider` roots the named record and its dependencies without selecting it for local calls. The published Psi artifact identifies each exported member and its checked implementation.
- A [compile-time invocation](compile_time_invocations/compile_time_invocations.rs) can supply a value required for preparation. Materialized calls, constant arguments, domain access plans, and fixed layouts run through the [side-table evaluator](compile_time_invocations/side_table.rs). The interpreter receives a checked invocation and returns its value and [evaluation record](representations/evaluation-receipts/accounting.rs).

The [representations](representations/) own the frozen `SyntaxTrees`, additive side-tables, declaration selection, and shared schemas across stages. Published Psi goes to the [artifact writer](../psi/artifact/codec/) or stays in memory for native compilation with the [provider choices for its deployment](representations/published-target-providers/publication.rs).

## Native borrows

The Rust frontend accepts a known-size referent for `borrow_at` and
`borrow_mutable_at`. A fixed array such as `[u8; 4]` supplies its extent
through the type. The slice forms supply a separate element count for a bounded
borrow. A bare address supplies no element count for `[u8]`.
An existing shared slice carries its bounds, so `upgrade_mutability::<[u8]>`
can retain them when it produces a mutable slice.
