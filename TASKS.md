# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

*(Legacy Mark3 monolith compiler retired to `__recycling/mark3/`; active Omega compiler work now wires canonical 1:1 `source-rust/` stages end-to-end under `source/subsystems/compiler/`.)*

## Priority (human-set only)

## Compiler and proof closure

- **LAYOUT-RENAME.** Rename `FixedLayout<Value>` to `Layout<Value>` and align `OmegaLayout` default-policy references across `source/library/core/memory/layout.omg`, `source-rust/`, `source/`, tests, samples, and remaining `wiki/` references to match [wiki/spec/layouts/plans.md](wiki/spec/layouts/plans.md).
  Acceptance: `git grep FixedLayout` returns zero matches in `source/`, `source-rust/`, `tests/`, `samples/`, and `wiki/spec/`, and the layout/codec tests pass.
