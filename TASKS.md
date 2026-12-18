# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

*(Legacy Mark3 monolith compiler retired to `__recycling/mark3/`; active Omega compiler work now wires canonical 1:1 `source-rust/` stages end-to-end under `source/subsystems/compiler/`.)*

## Priority (human-set only)

## Compiler and proof closure

- **OMEGA-LAYOUT-POLICY.** Expose `OmegaLayout<Value>` / `OmegaPolicy<Value>` in `source/library/core/memory/` as the named default `Layout<Value>` policy matching [wiki/spec/layouts/plans.md](wiki/spec/layouts/plans.md).
  Acceptance: `OmegaLayout<T>` resolves as a `LayoutStorage<T, OmegaPolicy<T>>` alias whose validated plan matches default Omega storage across layout queries, recasts, and native/Psi tests.
