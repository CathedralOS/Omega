# Omega-Written Compiler (`source/subsystems/compiler/`)

This subsystem is the Omega-written product compiler, converging onto the same
numbered `NN_x-to-y` / `NN_x-to-x` pipeline architecture and additive
side-table contracts as [source-rust/subsystems/compiler/](../../../source-rust/subsystems/compiler/README.md).
See [compiler_pipeline_architecture.md](../../../wiki/drafts/designs/compiler_pipeline_architecture.md)
for the full stage contracts, invariants, and execution plan.

## Governing Rules

1. **Additive zero-copy side-tables:** Allocate only two full-program frontend
   representations (`Ast` and `TerminalPsi`). Every intermediate stage moves
   prior immutable tables by ownership (zero copy) and appends only its new
   disjoint side-table (including per-specialization slices for monomorphized
   generic bodies). Drop frontend tables right after lowering to `TerminalPsi`.
2. **Strict `NN_x-to-y` / `NN_x-to-x` stage boundaries:** Keep numbered
   `x-to-y` representation stages and decoupled `x-to-x` optimization stages
   (bypassable via `--no-opt`, with `Check` running before `psi_opt` and
   re-checking post-opt output as an internal self-check). Split large single
   files (`index.omg`, `lower.omg`, `check.omg`, `emit.omg`) into these bounded
   stage packages enforced by `mbx xtask check-boundary`.
3. **1:1 differential parity and measured backports:** Use `source-rust/` as
   the differential oracle (`LoweredPsi`, `PublishedPsi`, native/Psi agreement)
   and keep self-hosting green on every PR. Any design or data-layout
   improvement proven by measurement here — including flat arenas, ZII handles,
   cutting `Box`/`Rc`/`BTreeMap`/`Vec` churn, or ideas drawn from
   [wiki/drafts/designs/mark3/](../../../wiki/drafts/designs/mark3/README.md) —
   must fit inside this pipeline and be backported to `source-rust/` when it
   pays back (with large Rust-side structural rewrites gated by owner approval).
4. **Compact data layout and early `--stats`:** Keep `Ast` nodes fixed-size
   (~16–24 bytes, no `Vec`/`String`/`Box` inside nodes; variable children in
   flat `extra: Vec<u32>`, identifiers in `StringPool`), store `(start_byte,
   len)` spans in a cold parallel array, prefer dense `u32` sentinel arrays
   (`0 = NONE`) over `HashMap`/`BTreeMap`, use thread-local ingest arenas with
   pre-sizing and per-machine scratch reuse, and track per-stage work-trigger
   currencies via `--stats`.

## Current Layout

| Directory | Converged role & stage structure | Enforcement |
| --- | --- | --- |
| [foundation](foundation) | Shared arenas, canonical dense ZII handles (`FileId`, `DeclId`, `ExprId`, `StmtId`, `TypeSyntaxId`, `SymbolId`, `TypeId`, `SpecId`), additive side-table definitions, `FlatIR`, and `PipelineStats` (`compiler_foundation`). | Source-free foundation checked by `mbx xtask check-boundary`. |
| [source-to-psi](source-to-psi) | Frontend pipeline (`compiler_source_to_psi`): `driver/` orchestrator, `representations/` stage handoffs, `pipeline/00_ingest`..`03_check` (`NN_x-to-y` / `NN_x-to-x` stage packages), and root `*_test.omg` suites; legacy root monoliths retired. | Stage DAG and source-free `03_check/` enforced by `mbx xtask check-boundary`. |
| [psi-to-native](psi-to-native) | Native backend pipeline (`compiler_psi_to_native`): `driver/` orchestrator, `representations/` stage handoffs, and `pipeline/00_admit`..`03_emit` (`NN_x-to-y` / `NN_x-to-x` stage packages); legacy root monoliths retired. | Stage DAG enforced by `mbx xtask check-boundary`. |
| [math-kernel](math-kernel) | Predicative sMLTT proof kernel (`whnf`, `typing`, `inductive`, `certificate`), imported by `source-to-psi/representations/lowered_psi.omg` and `source-to-psi/driver/declaration_proofs.omg` and invoked for declaration proof checks by `source-to-psi/pipeline/03_check/02_checked-psi-to-published-psi/publish_psi.omg` (while `03_check/00_lowered-psi-to-checked-psi` runs structural ownership, interval/zone, and numeric/capability checks). | Source-free kernel invoked via `lowered_psi.omg` inside `03_check/` and `driver/`, enforced by `mbx xtask check-boundary`. |
