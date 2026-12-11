# Omega in Omega

The Omega implementation has a hosted application, shared foundations and
compiler subsystems corresponding to the [Rust implementation](../source-rust).
The compiler subsystems follow
[compiler_pipeline_architecture.md](../wiki/drafts/designs/compiler_pipeline_architecture.md)
(also summarized in [subsystems/compiler/README.md](subsystems/compiler/README.md)):
numbered `NN_x-to-y` / `NN_x-to-x` stages, additive zero-copy side-tables over
frozen `Ast` and `TerminalPsi`, 1:1 differential parity with `source-rust/`,
and measured backporting of proven improvements to `source-rust/`.
This tree also ships the language libraries that Omega programs import.

The self-hosted compiler closure (`foundation/`, `subsystems/source/`,
`subsystems/compiler/`, `subsystems/interpreter/`, `subsystems/package-manager/`,
and `application/construction/`) stays within the
[self-host Omega subset](../bootstrap/omega/SUBSET.md), enforced by
`cargo xtask check-rules`. Bundled libraries under `library/` belong to full
Omega and are not restricted to that subset.

| Directory | Responsibility |
| --- | --- |
| [application](application) | Hosted `omega` CLI, project loading, command dispatch and output. |
| [foundation/arena](foundation/arena) | Generational handles, contiguous handle spans, inline-to-spilled `HandleSet`, `SlotArena`, `HierarchyArena`, `OrderedRootArena`, `NormalizedIdentitySet`, dense `IdTable`/`IdSet`, and `IndexHasher` (`omega_arena`). |
| [foundation/bignum](foundation/bignum) | Exact arbitrary-precision `BigInt`, gcd-reduced `BigRational`, `ExactFloat`, IEEE-754 bit codecs, and decimal/radix text conversion (`omega_bignum`). |
| [foundation/diagnostics](foundation/diagnostics) | Structured compiler diagnostics, 360 refusal kinds, resource provisions, and text/location formatting (`omega_diagnostics`). |
| [foundation/record-storage](foundation/record-storage) | Bounded graph-preserving binary record writer/reader with shared identity, renumbering, and generation remapping (`omega_record_storage`). |
| [foundation/source-text](foundation/source-text) | Byte-offset source spans, UTF-8 positions, shared byte ranges, and escaped literal formatting (`omega_source_text`). |
| [foundation/wire](foundation/wire) | Little-endian wire codecs, bounded cursor, FNV-1a, BLAKE3 domain digest encoder, and collision-checked SHA-1DC (`wire`). |
| [subsystems/source](subsystems/source) | Source lexer and lexical tests (`omega_source`). |
| [subsystems/compiler/foundation](subsystems/compiler/foundation) | Shared compiler arenas, handles, and foundation primitives (`compiler_foundation`). |
| [subsystems/compiler/psi](subsystems/compiler/psi) | Portable Psi `TerminalMachine` IR (`psi.omg`), domain resolution (`types/domains.omg`), constant byte observation (`semantics/constant_bytes.omg`), storage geometry, packing, and codec/semantic tables (`compiler_psi`). |
| [subsystems/compiler/source-to-psi](subsystems/compiler/source-to-psi) | The [driver](subsystems/compiler/source-to-psi/driver/driver.omg) checks a source file or indexed project using the indexer, monomorphizer, lowerer and lowered-form checker (`compiler_source_to_psi`). |
| [subsystems/compiler/psi-to-native](subsystems/compiler/psi-to-native) | The [native driver](subsystems/compiler/psi-to-native/driver/driver.omg) selects the x86-64 or ARM64 emitter and patches calls. PE32+, ELF64 and Mach-O64 writers produce the image (`compiler_psi_to_native`). |
| [subsystems/interpreter](subsystems/interpreter) | Psi wire encoder and interpreter support (`omega_interpreter`). |
| [subsystems/package-manager](subsystems/package-manager) | Dependency graphs, package identities, lockfiles, snapshots and build-action review (`omega_package_manager`). |
| [library](library) | Expose core, allocation and standard-library code to Omega programs. |
