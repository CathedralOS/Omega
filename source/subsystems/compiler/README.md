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

## Current Layout

| Directory | Current role | Target migration |
| --- | --- | --- |
| [foundation](foundation) | Shared arenas, handles, and flat IR representations (`compiler_foundation`). | Canonical dense handles (`FileId`, `DeclId`, `ExprId`, `StmtId`, `TypeSyntaxId`, `SymbolId`, `TypeId`, `SpecId`) and additive table definitions. |
| [source-to-psi](source-to-psi) | Driver, indexer, monomorphizer, lowerer, lowered-form checker, and `psi_opt` (`compiler_source_to_psi`). | Split into four numbered stages (`00_source-files-to-resolved-program` through `03_lowered-psi-to-published-psi`) with nested `NN_x-to-y` / `NN_x-to-x` sub-stages. |
| [psi-to-native](psi-to-native) | Native driver, register allocator, x86-64/ARM64 emitters, container writers, and object verifier (`compiler_psi_to_native`). | Organize into four numbered stages (`00_published-psi-to-target-program` through `03_machine-program-to-verified-image`) with nested `NN_x-to-y` / `NN_x-to-x` sub-stages. |
| [math-kernel](math-kernel) | Predicative sMLTT proof kernel (`whnf`, `typing`, `inductive`, `certificate`). | Invoked by `03_lowered-psi-to-published-psi/00_lowered-psi-to-checked-psi` alongside structural ownership and interval/zone checking. |
