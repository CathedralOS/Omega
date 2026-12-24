# Omega Samples

`samples/` is organized into two top-level tiers:

- **`samples/programs/`** — Standalone, runnable Omega programs for humans, demos, and the `RC-REPRESENTATIVE-PROGRAMS` release gate (`basics`, `algorithms`, `arithmetic`, `collections`, `text`, `audio`, `games`, `interpreters`, `rendering`, `simulation`, `systems`, `verification`, `scientific`, `gui`, `uefi`).
- **`samples/spec/`** — Positive/negative specification-conformance twins mirroring `wiki/spec/`:
  - `samples/spec/language/` — numeric values, SIMD, effects, termination, concurrency, generics, conformances, machines, reflection, domains, contracts, patterns, expressions, modules, assembly.
  - `samples/spec/resources/` — ownership, lifetimes, borrows/loans, storage, extents, allocation, native borrows (`Unsafe`), content custody, suspension, device access.
  - `samples/spec/layouts/` — layout plans, recasts, codecs, C layout, bit observation, byte roundtrips, ABI geometry.
  - `samples/spec/verification/` — quotients, lemmas/axioms, propositions, erased values, witnesses, laws, data invariants.
  - `samples/spec/build/` — entry roots, provider selection, foreign bindings, calling plans, permissions, behavior exclusions.
  - `samples/spec/packages/` — package review, locks, boundaries, opaque carrier exchange, staged inputs.
  - `samples/spec/support/` — shared dependency packages referenced by cross-package spec twins via `Source::Path`.

## Running samples

```bash
# Run all samples (uses content-hashed cache in build/sample-gate-cache/):
./target/release/xtask sample-gate

# Run only runnable programs or only spec twins:
./target/release/xtask sample-gate --programs-only
./target/release/xtask sample-gate --facts

# Run one sample or subtree (pass --no-cache to force fresh execution):
./target/release/xtask sample-gate --filter samples/programs/basics/cli_mvp
./target/release/xtask sample-gate --filter samples/spec/language/termination_ceiling
```
