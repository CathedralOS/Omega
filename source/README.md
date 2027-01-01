# Omega in Omega

The Omega implementation has a hosted application, shared foundations and
compiler subsystems corresponding to the [Rust implementation](../source-rust).
The [compiler map](subsystems/compiler/README.md) shows the numbered source
and native stages. Both implementations share these stage names and target
behavioral parity (spec verdicts, Psi artifacts, diagnostics, and native
outputs) rather than file-for-file Rust mirroring. Do not port Rust-only
caches, serialization workarounds, or unwired subsystems into `source/`. A
matching path alone says nothing about which inputs the hosted compiler accepts.
This tree also ships the [libraries](library/README.md) that programs import.
The [hosted worker pool](hosted/worker-pool) and [strip pool](hosted/strip-pool)
are ordinary path dependencies. Their native callbacks require the full language,
so they live outside the [bootstrap subset](../bootstrap/omega/SUBSET.md).

## Follow a request across both trees

| Decision | Omega | Rust |
| --- | --- | --- |
| Which command did the user request? | [Parse](application/arguments/arguments.omg) and [dispatch](application/application.omg) | [Parse](../source-rust/application/src/arguments/arguments.rs) and [dispatch](../source-rust/application/src/main.rs) |
| What project and dependencies are available? | [Project build](application/project_build/project_build.omg) and [package manager](subsystems/package-manager/README.md) | [Project build](../source-rust/application/src/project_build/project_build.rs) and [package manager](../source-rust/subsystems/package-manager/README.md) |
| How does source become Psi? | [Source stages](subsystems/compiler/source-to-chi/README.md) | [Source stages](../source-rust/subsystems/compiler/source-to-chi/pipeline/README.md) |
| What does the program mean? | [Psi semantics](subsystems/compiler/psi/semantics/README.md) | [Psi semantics](../source-rust/subsystems/compiler/psi/semantics/src/lib.rs) |
| How does the host run it? | [Interpreter](subsystems/interpreter/README.md) or [native pipeline](subsystems/compiler/psi-to-code/README.md) | [Interpreter](../source-rust/subsystems/interpreter/README.md) or [native pipeline](../source-rust/subsystems/compiler/psi-to-code/README.md) |

For an Omega import like `use {cli_options}/compile.omg`, look in the
caller's [product plan](application/product.omg) for the dependency path.
The package's [build.omg](application/arguments/options/build.omg) declares
its name. An unqualified import starts at the package root. In Rust, follow
the module declaration and any `#[path]` on it.

## When a package moves or gains a dependency

Start at the caller's `build.omg` and follow its `Build::dependency` paths.
For a package in the hosted application, also check the
[bootstrap hosted graph](../tests/bootstrap/independent/construct/lib/hosted_graph.omg).
The bootstrap adapter reads the pinned rows in
[hosted-product.sources](../tests/bootstrap/independent/hosted-product.sources)
together with the base `HOSTED_INPUTS` graph in `hosted_graph.omg`.
For example, the [application entry](application/project_build/entry/build.omg)
registers the [host request package](subsystems/compiler/build/evaluation/host/requests/build.omg),
so `build_host_requests` belongs under `build_entry`.

Run the [capture tests](../tests/bootstrap/independent/construct/tests_cli/build.omg)
from the repository root to check paths, package names and registrations.

```sh
omega run --tests tests/bootstrap/independent/construct/lib/build.omg
omega build tests/bootstrap/independent/construct/tests_cli/build.omg
```

## Package responsibilities

The compiler foundations, source, compiler, interpreter and package manager
subsystems stay within the
[self-host Omega subset](../bootstrap/omega/SUBSET.md), enforced by
`./target/release/xtask check-rules`. Bundled libraries under `library/` belong to full
Omega and are not restricted to that subset.

| Directory | Responsibility |
| --- | --- |
| [application](application) | Hosted `omega` CLI, project loading, command dispatch and output. |
| [foundation/arena](foundation/arena) | Generational handles, contiguous handle spans, inline-to-spilled `HandleSet`, `SlotArena`, `HierarchyArena`, `NormalizedIdentitySet`, dense `IdTable`/`IdSet`, and `IndexHasher` (`omega_arena`). |
| [foundation/bignum](foundation/bignum) | Exact arbitrary-precision `BigInt`, gcd-reduced `BigRational`, `ExactFloat`, IEEE-754 bit codecs, and decimal/radix text conversion (`omega_bignum`). |
| [foundation/diagnostics](foundation/diagnostics) | Structured compiler diagnostics, 360 refusal kinds, resource provisions, and text/location formatting (`omega_diagnostics`). |
| [foundation/record-storage](foundation/record-storage) | Bounded graph-preserving binary record writer/reader with shared identity, renumbering, and generation remapping (`omega_record_storage`). |
| [foundation/source-text](foundation/source-text) | Byte-offset source spans, UTF-8 positions, shared byte ranges, and escaped literal formatting (`omega_source_text`). |
| [foundation/wire](foundation/wire) | Little-endian wire codecs, bounded cursor, FNV-1a, BLAKE3 domain digest encoder, and collision-checked SHA-1DC (`wire`). |
| [subsystems/source](subsystems/source) | Source lexer and lexical tests (`omega_source`). |
| [subsystems/compiler/foundation](subsystems/compiler/foundation) | Shared compiler arenas, handles, and foundation primitives (`compiler_foundation`). |
| [subsystems/compiler/psi](subsystems/compiler/psi) | Portable machine and type records, storage geometry, semantic checks and artifact codecs (`compiler_psi`). |
| [subsystems/compiler/source-to-chi](subsystems/compiler/source-to-chi) | The [batch path](subsystems/compiler/source-to-chi/driver/source_batch) parses, resolves, types, prepares and lowers source (`compiler_source_to_chi`). |
| [subsystems/compiler/psi-to-code](subsystems/compiler/psi-to-code) | The [native driver](subsystems/compiler/psi-to-code/driver/psi_to_native.omg) selects the x86-64 or ARM64 emitter and patches calls. PE32+, ELF64 and Mach-O64 writers produce the image (`compiler_psi_to_code`). |
| [subsystems/interpreter](subsystems/interpreter) | Execute source and saved Psi through the interpreter (`omega_interpreter`). |
| [subsystems/package-manager](subsystems/package-manager) | Dependency graphs, package identities, lockfiles, snapshots and build-action review (`omega_package_manager`). |
| [library](library) | Expose core, allocation and standard-library code to Omega programs. |
