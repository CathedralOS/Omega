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

## Bundled library boundaries

- **FREESTANDING-HARDWARE.** Consolidate `arch/` and `system/arch/` into one bundled `hardware` package with x86-64 and AArch64 intrinsics. Move portable `system/simd/` into `hardware/simd/`. Keep compiler-recognized primitives in `core/hardware/` and OS services in `system/`. Reconcile unique operations, CPU-feature contracts and slice bounds; migrate the lexer, tests, bundle manifest and docs, then remove the old paths and package.
  Acceptance: A freestanding kernel consumer like Cathedral can use both SIMD layers without a direct or transitive `system` dependency or hosted bindings. Cross-build both architectures, verify portable results in Psi and native execution, and retain missing-feature and out-of-bounds rejection tests.
- **UNIFY-BUMP-ALLOCATOR.** Fold `allocation_bump` into `allocation/bump/` with one public `Bump` type and implementation. Migrate consumers, bundle metadata and docs; remove the sibling dependency and transfer/restore wrappers. Fix any full-package checking failures in `allocation` rather than splitting the strategy back out.
  Acceptance: A freestanding UEFI client reviews and uses the bundled `allocation` package without `system`. Prove bounded allocation, exhaustion, reset and release; reject an unproved carve and reset with outstanding storage. Keep the vector implementation in the same package review.
