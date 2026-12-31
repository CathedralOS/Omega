# Chi implementation plan

**Do not work on this unless given explicit permission**

[Implementation issue #30814](https://github.com/CathedralOS/Omega/issues/30814) is reserved for one
owner-designated implementer. An open issue, a passing check or an available
worktree does not grant permission. Once authorized, start without waiting
for bootstrap.
Chi may take priority over self-hosting. Neither bootstrap completion, a settled
Stage 05/06 implementation, nor a timing threshold gates this work.

## Outcome

A lifter such as [Silicon](https://github.com/CathedralOS/Silicon) can hand a
typed block to Omega, borrow an existing host record, call a declared helper,
and produce checked Psi or native code without printing or reparsing `.omg`.
A separate process can submit the same program as versioned Chi bytes.
Ordinary builds retain their existing storage lifetimes and pay no mandatory
encoding, decoding, second whole-program copy, or second validation walk.

Read [Chi](../spec/chi/chi.md), [toolchain libraries](../spec/packages/toolchain.md),
[Psi publication](../spec/terminal-psi/product.md), [proof contracts](../spec/proofs/contracts.md),
[Build execution](../spec/build/execution.md) and [compiler storage](../spec/build/compiler_storage.md).
The spec owns behavior. This plan orders the implementation and verification.
Proposal 0003 is the historical design discussion.

## Start at the live handoff

In the [Rust product driver](../../source-rust/subsystems/compiler/source-to-psi/driver/compile_product/pipeline/execution.rs),
trace `extract_side_table_bodies` through `finish_extracted_side_table_bodies`.
The driver can release body arenas between them. It still passes frontend
metadata. Inventory every remaining read before cutting the boundary.
[Body](../../source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/body/body.rs)
already uses resolved identities and assumes admitted input.
[ExtractedSideTableBodies](../../source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/orchestration/roots_lowering/roots_lowering.rs)
also carries compiler decisions. Neither record is a public builder or a wire schema.
[PreparedCompilation](../../source-rust/subsystems/compiler/source-to-psi/representations/lowered-program/lowered_program.rs)
is too late. An omitted obligation there would be invisible to the checker.

Follow the [Omega driver](../../source/subsystems/compiler/source-to-psi/README.md)
and [wave publication](../../source/subsystems/compiler/source-to-psi/driver/source_batch/wave_publication.omg)
for the corresponding live path. Use [Psi](../../source-rust/subsystems/compiler/psi/psi.rs)
as the model for separating in-memory data, codecs and admission.
Reconfirm these entry points on latest main before editing.

## Compilation paths

```text
Omega source -> source-to-chi -----------------> admitted Chi
builder -> untrusted Chi -> external admission -> admitted Chi
wire -> decode -> untrusted Chi -> same admission

admitted Chi -> chi-to-psi -> checked Psi -> interpreter or psi-to-code
```

Keep public construction and artifact access in `{omega}/compiler/chi.omg`,
Psi inspection in `{omega}/compiler/psi.omg` and compiler invocation in
`{omega}/compiler/compiler.omg`. Do not rely on a caller-set "trusted" bit.
An in-memory generator can be just as wrong as a remote one.

## Delivery order

Lead with the Rust compiler as the executable reference for the new Chi
stage. Follow with the Omega-written compiler. Keep a shared fixture corpus
from the first slice. For every existing stage changed in both trees, land
the Omega behavior and focused package tests with the Rust change. Identify
any genuinely absent stage in the PR and keep its parity work on this issue.
The milestone requires both compilers. Keep each change on a live path.

### 1. Capture the baseline and define the split

- Record the revision, host, worker budget, targets, flags, workload and
  repeated timings before changing the pipeline. Collect peak memory and
  allocations where available. Use `--timings` on ordinary products, the
  compiler itself and Silicon blocks. Separate formatting, disk or memory
  staging, Stages 00–04, extraction, elaboration, checking, publication and
  native emission. Native throughput alone says nothing about compile latency.
- Trace one slice load through both trees. Classify the data it consumes as
  producer requests, admitted identities, or compiler-derived evidence.
  Capture a valid and a failing version with exact diagnostic sites.
  Proceed even if formatting is a small share of total time.

### 2. Extract the canonical handoff

- Split inside today's Stage 05. Move source-specific resolution and body
  extraction to `source-to-chi`. Give `chi` ownership of the representation,
  construction, external admission and artifact codec. Give `chi-to-psi`
  ownership of shared elaboration, obligation derivation, checking and
  publication. Keep `psi-to-code` and the interpreter consumers of Psi.
- Preserve the full internal semantics including mathematics, generic proof
  forms, conformances, qualifications, authorities and diagnostic origins.
  Extract the facts needed after frontend release. Remove syntax and side-table
  lookups from downstream stages. Preserve dependency and recursive call
  information across the last use of each body.
- Use dense handles, flat tables, borrowed views and reusable wave storage.
  Use existing allocations directly where possible. Avoid fixed wave byte
  limits, AST adapters in consumers, or a per-node dispatch on input origin.
  Keep the driver, boundary checks, build inputs, fixtures and navigation
  aligned when moving directories. Delete superseded paths at cutover.
- Recheck ordinary source behavior, diagnostics, Psi and native outputs.
  Measure CPU and peak memory against step 1. Investigate regressions before
  widening the public API.

### 3. Deliver a usable generator and compiler library

- Ship version-matched Chi, Psi and compiler interfaces offline. Keep pure
  construction possible in caller storage without the compiler dependency.
  Bind the compilation interface to the toolchain's actual checking and
  publication path. Test a disconnected consumer with no Git fetch and a
  builder-only consumer with no backend linkage.
- First vertical slice: generate a typed machine that loads a byte from a
  shared slice under an index precondition. Register declarations before
  bodies so an authored caller can use it and the generated machine can call
  an authored helper. Run via Psi and native. Remove the precondition with
  no other bound and verify refusal at the generated load.
- Expand to concrete scalars, arrays, slices, records and sums, borrows,
  nested machines, matches, transitions, ranking terms, contracts, secret
  qualifications and checked SIMD. Resolve imported nominal types and
  requirement slots in the receiving compilation. Exercise a borrowed
  `GuestState` and an explicitly admitted memory-mapped I/O helper.
  Retain a generator location such as a guest PC and operation index.
- The compiler validates external input before trusted lowering. Share
  semantic constructors with source. Recompute ownership, cleanups,
  restoration, history, proof obligations and witnesses in the compiler.
  Finishing a builder must confer no admission seal.

### 4. Implement the optional wire path

- Specify the exact versioned encoding beside the codec with byte-level
  vectors. Encode producer-visible operations, contracts, import references
  and origins. Exclude process pointers, session handles, compiler evidence
  and deployment grants. Decode with checked lengths, tags and references,
  then use the same admission path as the builder. Rebind every import.
- Exercise independent producers, deterministic encode/decode, cross-compiler
  vectors, stale versions, truncation, invalid IDs, cyclic value definitions
  and attempted evidence injection. Evolve the pre-release codec and fixtures
  together. Keep the ordinary compiler path free of wire work.

### 5. Prove parity and integrate a real producer

- Run identical source, builder and wire cases through both compilers.
  Compare accepted behavior, rejection causes and locations. Cover missing
  bounds, overflow, unranked cycles, bad transitions, illegal moves and
  loans, forged or stale identities, inaccessible fields, contract mismatches,
  unapproved reach, secret-dependent violations and invalid SIMD forms.
  Include reciprocal calls and recursion across source and generated bodies.
- Compile real Silicon ALU, memory, floating-point and Paired-Singles blocks
  from structured input. Coordinate upstream edits with the repository owner.
  Compare disk source, memory source, builder and wire paths under the same
  targets and options. Check returned values, guest state, memory effects
  and failures against the reference. Report compilation and generated-code
  throughput separately. Retain the comparison corpus as test inputs.
- Use `cargo test --release -p <affected-crate> --test <suite>` and
  `omega run --tests <package>/build.omg` for focused Rust and Omega tests.
  Check Psi and native independently against expected results before
  `omega build --compare-tests`. Run `omega --check source/application/build.omg`
  for public Omega changes. Run target validators and repository gates
  under [the testing rules](testing.md). Record exact commands and measurements
  in the landing PRs. Use the authorized LAN hosts for heavy checks.

## Completion and scope

Close only when both product compilers accept the shared corpus through
memory and wire, refuse invalid twins before publication, support mixed
composition, and a real generator runs without source text. Publish the
ordinary compilation cost comparison and account for any measured regression.
If handing off, record the revision, passing commands, first failing case
and next action.

Keep the bootstrap input contract and Omega-in-Epsilon subset unchanged.
The product compiler may use its internal Chi handoff when compiling itself.
Bootstrap compilers and inputs need no external Chi support. Keep the public builder, wire consumer and runtime compiler hosting
out of the bootstrap-only closure. Reuse existing provider, installation
and retirement contracts. Runtime loading, hot replacement, compiler disk
caches and a new CLI command are outside this work.
