# Fact samples

This directory contains retained fact samples and is subject to the repository's
[freeze](../../../AGENTS.md#no-omg-file-bloat). Follow the current repository
testing instructions when repairing a sample. Shared dependency packages are
described below.

Families are grouped into two tiers:

- `core/` (244 families): core language semantics — scalars and arithmetic,
  records, cases, arrays, slices, views, pattern matching and joins, loans,
  ownership and cleanup, generics, requirements and dynamic dispatch, nested
  machines and termination, and contracts/domains.
- `extended/` (155 families): subsystem, low-level, and matrix coverage —
  inline assembly, atomics, FFI/C-layout/ABI/calling plans/layout geometry,
  fixed-layout/byte recasts and placement, build/providers/package boundaries,
  reflection, crash handlers, suspension, and width/size/depth micro-variants.

For a native/Psi comparison, run:
- `mbx xtask sample-gate --facts-core` for core language facts only
- `mbx xtask sample-gate --facts` for all fact samples (`core/` and `extended/`)
- `mbx xtask sample-gate --filter samples/cli/facts/<tier>/<name>` for one family

To interpret a single positive place, use `omega run <place>/main.omg` from
that sample.

## Dependency packages

Named decision: `fact-sample-dependency-packages`, ratified 2026-11-13.

A fact sample that crosses a package or component boundary keeps its dependency packages under `samples/cli/support/fact_dependencies/`, outside this frozen directory, and each place reaches its package through a relative `Source::Path`. There is one package per distinct dependency contract: equivalent copies are shared, and a variant that distinguishes a test, such as a negative twin's weaker published contract, stays a separate package. A missing dependency is a repository defect, not an intended negative outcome. Restoring one keeps the boundary the sample exists to cross: no same-package helper and no fusing of independently produced components. This directory's freeze is unchanged.
