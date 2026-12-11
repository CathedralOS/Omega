# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

## Priority (human-set only)

## Compiler and proof closure

- **SELFHOST-LINUX.** Derive private termination for unchanged `codegen_heavy` and resolve the Stage 2 trait-operation signature mismatch in `cli/standalone_core.omg`. Stage 1 built from `1a62f4400fa` clears the `scalar_module_declarations.omg` refusal on the archived application, the original application, and the invocation from `source/application`. All three now report `err=35, stage=index, pos=149696` after loading 250 files across 20 packages. Stage 1 build and run still refuse `codegen_heavy` with `err=55, stage=check, pos=34731`. Rust native and Psi agree. Fix the hosted Psi packed-literal write offset before comparing the unchanged workload again. A standalone 15/16-byte literal probe reproduces the mismatch at the packed-write threshold. The [Linux scorecard](wiki/benchmarks/linux_x86_64.md#linux-self-host) and [#12663](https://github.com/CathedralOS/Omega/pull/12663) give the reproduction. Align hosted Build Psi publication with the Rust envelope. Acceptance: Stage 1 builds and launches Stage 2, both hosted generations agree with the Rust PublishedPsi oracle on all three static workloads, and their native and Psi executions agree. Publish the resulting timings in the Linux scorecard.
