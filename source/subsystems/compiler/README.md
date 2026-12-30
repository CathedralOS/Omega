# Omega-Written Compiler (`source/subsystems/compiler/`)

This subsystem is the Omega-written product compiler, converging onto the same
numbered `NN_x-to-y` / `NN_x-to-x` pipeline architecture and additive
side-table contracts as [source-rust/subsystems/compiler/](../../../source-rust/subsystems/compiler/README.md).
See [compiler_pipeline_architecture.md](../../../wiki/development/compiler_pipeline_architecture.md)
for the single-architecture blueprint, stage contracts, silicon-floor layouts,
ratchets, and convergence checklist.

## Governing Rules

1. **Additive zero-copy side-tables:** Allocate only two full-program frontend
   representations (`Ast` and `TerminalPsi`). Every intermediate stage moves
   prior immutable tables by ownership (zero copy) and appends only its new
   disjoint side-table (including per-specialization slices for monomorphized
   generic bodies). Drop frontend tables right after lowering to `TerminalPsi`.
2. **Strict `NN_x-to-y` / `NN_x-to-x` stage boundaries:** Keep numbered
   `x-to-y` representation stages and decoupled `x-to-x` optimization stages
   (bypassable via `--no-opt`, with `Check` running before `psi_opt` and
   re-checking post-opt output as an internal self-check). Keep one canonical implementation and one execution path per stage inside
   these bounded stage packages enforced by `./target/release/xtask check-boundary`
   (no dual paths, no compatibility shims, and no fixed `MAX_*` ceilings).
3. **Behavioral parity, never file-for-file Rust mirroring:** Use `source-rust/`
   as the differential oracle (`LoweredPsi`, `PublishedPsi`, native/Psi
   agreement) and keep self-hosting green on every PR. Match specification
   behavior and stage contracts, not Rust-internal helpers, `OnceLock`/`Weak`
   caches, or serialization workarounds. Keep the compiler in-memory (no
   on-disk build, object, proof, or interface caches), wire every new
   subsystem into the real build/run path instead of landing test-only islands,
   and delete obsolete mirrors whenever a subsystem is retired from
   `source-rust/`. Any design or data-layout improvement proven by measurement
   here — including flat arenas, ZII handles, or cutting container churn — must
   fit inside this pipeline and be backported to `source-rust/` when it pays
   back (with large Rust-side structural rewrites gated by owner approval).
4. **Compact data layout and early `--stats`:** Keep `Ast` nodes fixed-size
   (~16–24 bytes, no `Vec`/`String`/`Box` inside nodes; variable children in
   flat `extra: Vec<u32>`, identifiers in `StringPool`), store `(start_byte,
   len)` spans in a cold parallel array, prefer dense `u32` sentinel arrays
   (`0 = NONE`) over `HashMap`/`BTreeMap`, use thread-local ingest arenas with
   pre-sizing and per-machine scratch reuse, and track per-stage work-trigger
   currencies via `--stats`.

## Follow a compilation

Start in the [hosted project runner](../../application/project_build/project_build.omg).
The [compiler facade](facade/compiler.omg) describes the shared compiler
interface. The hosted runner also calls individual stage packages directly.

| Decision | Start here | Next owner |
| --- | --- | --- |
| What should the project produce? | [Build](build/compiler_build.omg) | [Inputs](build/inputs) and [planning](build/planning) |
| How does a file become a checked program? | [Source to Psi](source-to-psi/README.md) | [Source representations](source-to-psi/representations) |
| What does the checked program mean? | [Psi semantics](psi/semantics/README.md) | [Bounded](psi/semantics/proofs/bounded) and [mathematical](psi/semantics/proofs/mathematical) proofs |
| What survives publication? | [Artifact codec](psi/artifact/codec) | [Wire records](psi/artifact/wire/README.md) and [verification](psi/verify) |
| How does a host execute it? | [Interpreter](../interpreter/README.md) or [Psi to code](psi-to-code/README.md) | [Host services](../interpreter/host) or [target selection](psi-to-code/targets) |

For a scalar bootstrap program, follow [the Alpha ISA encoder](psi-to-code/targets/isa-alpha/README.md)
to see how the compiler emits a tape for `alpha_bootstrap`.

The [compiler foundation](foundation/README.md) holds identities and vocabulary shared
by these areas. Cross-subsystem facilities live in [foundation](../../foundation).
For the corresponding Rust entry points, see the [paired source map](../../README.md).

## Trace an import across packages

Start at the importing file's nearest `build.omg` and follow the registered
path to the provider. The [package graph](../../../tools/xtask/boundary/source_packages.omg)
checks direct registrations and follows dependency chains. The
[shared inputs](../../../tools/xtask/boundary/source_packages_contracts.omg)
identify which modules a particular consumer can read. For example,
[Build activation](build/evaluation/activation/proof_policy.omg) reads the
published layout. Only the [source publication stage](source-to-psi/pipeline/03_check/07_checked-program-to-psi/publish_canonical_psiart.omg)
writes those records on the source pipeline.

## Synchronization at publication

The [synchronization guide](psi/semantics/storage/synchronization/README.md)
connects the protocol adapter to lock-order checks, interrupt exposure,
conditional holds and private atomic retries.
