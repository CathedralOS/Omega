# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

## Priority (human-set only)

## Compiler and proof closure

- **SELFHOST-LINUX.** Derive private termination for `codegen_heavy` and fix the hosted index refusal in `scalar_module_declarations.omg` while building `source/application/build.omg`. The [#12663 reproduction](https://github.com/CathedralOS/Omega/pull/12663) at `157579ce59a` reported `err=55, stage=check, pos=34731` for both hosted build and run of the unchanged workload. Stage 2 reported `err=6, stage=index, pos=33774` in `scalar_module_declarations.omg` after loading 250 files across 20 packages. Align hosted Build Psi publication with the Rust envelope. The [Linux scorecard](wiki/benchmarks/linux_x86_64.md#linux-self-host) gives the reproduction commands. Acceptance: Stage 1 builds and launches Stage 2, both hosted generations agree with the Rust PublishedPsi oracle on all three static workloads, and their native and Psi executions agree. Publish the resulting timings in the Linux scorecard.
