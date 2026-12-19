# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

*(Legacy Mark3 monolith compiler retired to `__recycling/mark3/`; active Omega compiler work now wires canonical 1:1 `source-rust/` stages end-to-end under `source/subsystems/compiler/`.)*

## Priority (human-set only)

## Compiler and proof closure

- **OMEGA-LAYOUT-POLICY.** Expose `OmegaLayout<Value>` / `OmegaPolicy<Value>` in `source/library/core/memory/` as the named default `Layout<Value>` policy matching [wiki/spec/layouts/plans.md](wiki/spec/layouts/plans.md).
  Acceptance: `OmegaLayout<T>` resolves as a `LayoutStorage<T, OmegaPolicy<T>>` alias whose validated plan matches default Omega storage across layout queries, recasts, and native/Psi tests.
- **SIZED-BOOL-TYPING.** Implement [Boolean carriers](wiki/spec/language/numeric_values.md#width-indexed-booleans) in both compilers, including positive static widths, canonical type identity and contextual truth results.
  Acceptance: Both frontends agree on `bool1`, `bool8`, `bool<Width>`, generic positivity and guards without stored results. Reject zero or runtime widths, ambiguous materialization and implicit integer conversions.
- **SIZED-BOOL-EXECUTION.** Preserve width through reflection, layouts, Psi publication and verification, interpreter and native ABIs. Cover packed fields, arrays, padding, generic calls, optimized code and foreign storage.
  Acceptance: Both engines read `0x80` as true through `bool8` without modifying it. Assignment writes 1 or 0 without disturbing adjacent bits. Accept byte 2 in `boolean_representation_loan` and add a domain-restricted reject twin. Keep `crash_entry_boolean_view` rejecting when false remains possible.
- **SIZED-BOOL-CUTOVER.** Migrate the active Omega compiler, bundled libraries, samples and their READMEs, tools, bootstrap consumers and test inputs to widths chosen by their layout or ABI. Remove bare `bool` from both compilers and tooling.
  Acceptance: Hosted compiler rebuilds, representative programs run on both engines, and only diagnostic fixtures use the bare type spelling, rejected with the replacement guidance.

## Target-adaptive loop optimization

- **LOOP-OPT-PR1.** Extract shared loop-cost scoring (`Demand`/`LoopShape`) and `proves_stage03_disjointness` into `selected-instruction-analyses::loop_optimization` with deterministic dry-run decision diagnostics per [target_adaptive_loop_optimization.md](wiki/drafts/designs/target_adaptive_loop_optimization.md).
  Acceptance: Existing `auto_vectorize` callers emit identical decisions; diagnostic formatter and unit tests cover disjointness, recurrence bounds, and Zen 4 vs Apple M4 register budgets.
- **LOOP-OPT-PR2.** Add `FeatureAvailability` forward must-analysis over `CpuFeatureProbe`, preserve `block_entry_claims` in `SelectedFunctionContracts`, and attach `AccessFootprint` backing-storage provenance.
  Acceptance: Guarded AVX2 regions are recognized with zero dispatch overhead; disabled features and unresolved aliases fail closed.
- **LOOP-OPT-PR3.** Implement 128-to-256 contiguous lane pairing (`Contiguous32`) and an explicit lane-equivalence catalog in `SelectedLoopOptimization`.
  Acceptance: Portable 128-bit `.omg` loops emit YMM on AVX2, remain narrow without AVX2, and preserve exact Psi/native parity on odd trip counts.
- **LOOP-OPT-PR4.** Add 2D strided row pairing (`Independent16`) and `InLanes` widening, packing, and shuffle support.
  Acceptance: Representative FIR, transform, and clipping kernels emit paired-row AVX2 with zero cross-lane fixups.
- **LOOP-OPT-PR5.** Implement the joint width/interleave selector, candidate-local simplifier, and Tier 1-3 register-allocation fidelity.
  Acceptance: Predicted vs actual register pressure, spills, and cycles are verified on Zen 4 and Apple M4 with zero unexpected steady-state spill regressions.
- **LOOP-OPT-PR6.** Add opt-in hosted `SelectedLoopVersioning` and path-sensitive `vzeroupper` boundary verification.
  Acceptance: A single baseline x86-64 binary executes cleanly on both AVX2 and non-AVX2 hosts.
- **LOOP-OPT-PR7.** Extend `SelectedLoopOptimization` to general scalar counted loops and certified reductions, then retire `post_alloc_opt/aarch64_unroll.rs`.
  Acceptance: Parity across M4 and Zen 4 kernels with the legacy post-alloc byte-level unroller removed.
