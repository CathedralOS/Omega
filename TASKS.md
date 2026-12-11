# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

## Priority (human-set only)

## Compiler and proof closure

- **PROOF-NESTED-MIDPOINT.** Prove the original nested min/max midpoint of `binary_search_viz` within the stage 06 goal-step budget.
  - Reproduce on `00fbd975e189ca715338e050473be738900c30c6` with `mbx xtask sample-gate --target linux_x86_64 --exact --filter samples/programs/algorithms/binary_search_viz`. The sum at `main.omg:69:70` exhausts `proof_search_goal_steps` in native compilation and Psi preparation.
  Acceptance: Compose the nested min/max range facts within the existing budget, retain Exact overflow obligations, and match the sample's existing native and Psi output oracles.
