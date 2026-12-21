# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

*(Legacy Mark3 monolith compiler retired to `__recycling/mark3/`; active Omega compiler work now wires canonical 1:1 `source-rust/` stages end-to-end under `source/subsystems/compiler/`.)*

## Priority (human-set only)

## Compiler and proof closure

- **SIZED-BOOL-CUTOVER.** Migrate the active Omega compiler, bundled libraries, samples and their READMEs, tools, bootstrap consumers and test inputs to widths chosen by their layout or ABI. Remove bare `bool` from both compilers and tooling.
  Acceptance: Hosted compiler rebuilds, representative programs run on both engines, and only diagnostic fixtures use the bare type spelling, rejected with the replacement guidance.

## Target-adaptive loop optimization

- **LOOP-OPT-M4-RETIRE.** Verify Apple M4 kernel parity on `omega-mac` and retire legacy `post_alloc_opt/aarch64_unroll.rs`.
  Acceptance: Parity across M4 and Zen 4 kernels with the legacy post-alloc byte-level unroller removed.
