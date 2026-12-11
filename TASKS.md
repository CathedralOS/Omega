# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

## Priority (human-set only)

## Compiler and proof closure

- **SELFHOST-LINUX.** Resolve the Stage 2 trait-operation signature mismatch in `cli/standalone_core.omg` and align hosted Build Psi publication with the Rust envelope. Stage 1 built from `1a62f4400fa` clears the `scalar_module_declarations.omg` refusal on the archived application, the original application, and the invocation from `source/application`. All three report `err=35, stage=index, pos=149696` after loading 250 files across 20 packages. With the private termination and packed literal fixes in [#12747](https://github.com/CathedralOS/Omega/pull/12747), a product-only Stage 1 built in 331.2 seconds. Unchanged `codegen_heavy` builds with Stage 1 and exits 0 in native and Psi execution with stdout matching Rust byte for byte and empty stderr. Acceptance requires Stage 1 to build and launch Stage 2, both hosted generations to agree with the Rust PublishedPsi oracle on all three static workloads, and native and Psi executions to agree. Publish the resulting timings in the [Linux scorecard](wiki/benchmarks/linux_x86_64.md#linux-self-host).
