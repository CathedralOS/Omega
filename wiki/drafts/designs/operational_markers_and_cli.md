# Conservative acknowledgements and subsystem CLI migration

The rules live in
[call-site acknowledgements](../../spec/language/effects.md#call-site-acknowledgements)
and the [command-line contract](../../spec/build/command_line.md), including
[source rewriting](../../spec/build/command_line.md#source-rewriting) and
[required acceptance](../../spec/build/command_line.md#required-acceptance).
This note tracks only the implementation plan. The CLI parses
`omega source rewrite` but reports it unimplemented
(`omega-rust/omega/application/src/arguments/mod.rs`). **STATIC-MACHINE-MIGRATION**
tracks marker work and **RC-RELEASE-RECORD-AND-CLOSURE** tracks source rewrite
and CLI work in [TASKS.md](../../../TASKS.md). Delete this note when both close.

## Implementation route

1. Check required-envelope inclusion instead of exact marker equality. Keep
   combined marker order, reject duplicates, and enforce suspension placement
   whenever `suspend` appears. Base effects, call admission, continuations, and
   suspension carry on the checked envelope while keeping ordinary call fences.
   Audit code inferring effects from syntax bits, and keep callback upper-bound
   checks before specialization.
2. Expose source-edit analysis through a source-tooling facade reusing checked
   call contracts and retained spans. Keep the CLI as a router: no proof logic
   or direct compiler-stage calls.
3. Implement `redundant-call-markers` on exact source occurrences. Stage edits,
   recheck the full edited tree, then follow the multi-file commit/recovery
   contract. Add failure-injection tests for failed rechecks, changed files, and
   interrupted writes. Check-only runs never edit files.
4. Update parsers, help/errors, routing, tooling calls, tests, and docs
   together. Route both package audits under packages, keep locator/project
   modes separate, and keep both Psi inspection forms. Rename public `terminal`
   engine/work selectors to `psi`; internal enums, crate paths, wire tags, and
   historical records stay unchanged.
5. Register exact validator IDs with stage, product, and target scope. Run them
   through the compiler driver and emit report rows. Reject requests for stages
   that did not run; explain inapplicability when listing validators. Keep
   `--verify` package checks separate, and never add dummy validators for fake
   coverage.
6. Remove internal stage names from public help, reports, package/install
   guides, learn docs, and artifact text while keeping real pipeline
   distinctions and source terminal transfers.
