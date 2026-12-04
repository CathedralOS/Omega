# Pipeline placement audit

Historical snapshot of the cited commits; superseded gates, formats, and checker
names below are not active tasks. See
[verification placement](../../../source-rust/subsystems/compiler/README.md#verification-placement)
and [current task board](../../../TASKS.md) for current rules.

Mechanical check at `37d18e2104` (re-run at `be496d9a90`) of crate placement
against [placement and semantic ownership](../../../omega-rust/pipeline.md).
This checks only which bucket code lives in, not whether the code is right.
Rows for deleted files have been dropped, and the remaining row's path was
rechecked at `3b24dc9383`. Delete this file once that row-1 item moves to
`representations/`.

## Method

- `rg 'public struct \w*Identity'` over every `omega-rust/*/pipeline/` `src/`
  (durable identity types outside `representations/`).
- `rg 'Sha256::digest|sha2::'` over the same set (identity producers in
  transform crates).
- `find omega-rust/*/pipeline -name "*.rs" -path "*codec*"` (wire codecs
  outside `representations/`).
- `rg 'fn rewrite_|fn optimize_|fn lower_'` over `omega-rust/*/representations/`
  (transforms inside representation crates — 0 hits).
- `rg 'omega-'` over every `psi/` `Cargo.toml` (Psi→Omega deps — 0 hits).
- `rg 'static \w*(COUNTER|COUNT)|AtomicUsize|AtomicU64'` over
  `omega-rust/*/representations/` (allocation counters outside
  `tooling/artifacts`).
- `rg 'public struct \w*Arena|struct Interner'` over `omega-rust/omega/` (Omega
  duplicating Psi primitives — 0 hits).
- Crate naming: every `omega-rust/*/pipeline/` crate follows `X-to-Y`, with no
  umbrella or helper crates.

## Findings

**A durable identity producer lived inside a transform crate** — violating row 1
(`representations/` owns current program types, identities, raw evidence, and
codecs).

| Location | Content | Disposition |
| --- | --- | --- |
| `omega/compilation/pipeline/04_selected-instructions-to-selected-instructions/src/literal_fold_rewrites.rs` (`identity` module) | `LiteralFoldIdentity` content encoding and producer (type imported from `representations/selected-instructions`) | Resolved: `LiteralFoldIdentity` and other rewrite receipt digests were deleted; the transformation ledger records rewrites by kind |

## Rows verified clean

- **Psi→Omega dependency direction**: no `psi/` `Cargo.toml` depends on any
  `omega-*` crate.
- **Transformation inside representations**: zero `rewrite_/optimize_/lower_`
  functions under either `representations/` tree.
- **Omega re-implementing foundation primitives**: zero `Arena`/`Interner`
  types under `omega-rust/omega/`; all arenas and handles come from Psi
  `foundation/`.
- **Crate naming/umbrella hygiene**: every `omega-rust/*/pipeline/` crate is an
  `X-to-Y` or `X-to-X` transform, with no `helper`/`common`/`util` crates.
- **Allocation counters**: no `static` or atomic counters in representation
  crates (`AtomicU64` in `typed-trees` is type-name matching); timing code
  already lives in `tooling/artifacts` (`compile_timings`).

## Residual risk and trigger

Like the lookup-map census, this is a snapshot, not a CI gate. Putting a new
durable identity or wire codec in `pipeline/` or `compiler/` violates row 1
even if meant to be temporary: move it to `representations/` or document in the
PR why it cannot move.

## Rulings

Future sweeps can cite this ruling instead of re-auditing:

- **Boundary rule for future findings:** row 1 applies to codecs that serialize
  *compiler artifacts*. *Language-level* wire encode/decode operations (their
  interpreter execution and validation) belong with semantics even though they
  emit bytes, because they implement a user-program feature over primitives
  that already live in representations.
