# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

## Priority (human-set only)

## Compiler and proof closure

- **SELFHOST-LINUX.** Fix hosted lowering of the nested recursive transition in `parse_float_span` → `scan_int` in `source/subsystems/source/lexer.omg` and align hosted Build Psi publication with the Rust envelope. Stage 1 built from `c72c4f6fde7` loads 250 files across 20 packages, then reports `err=123, stage=lower, pos=62085` after lowering 147 machines. It reproduces on the product-only copy, the original product manifest, and from `source/application`. A reduced record-returning recursive transition reports lowering diagnostic `123` in Stage 1 and checks successfully in Rust. Acceptance requires Stage 1 to build and launch Stage 2, both hosted generations to agree with the Rust PublishedPsi oracle on all three static workloads, and native and Psi executions to agree. Publish the resulting timings in the [Linux scorecard](wiki/benchmarks/linux_x86_64.md#linux-self-host).
