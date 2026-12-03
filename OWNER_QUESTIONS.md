# Owner Questions

Only the two owners, Zac and Jarod, answer an entry. An owner's word in a
session is the ruling. To close an answered question at the owner's direction,
update the governing documentation or specification, point existing references
there, and remove the question from this queue in the same PR. Track any
remaining implementation work in the owning task.

Only unresolved owner-level language or architecture decisions belong here.
Settled decisions live in the specification and language guide; implementation
and deliberately deferred research live in `TASKS.md`. Questions are numbered
consecutively; pruning or adding one requires updating every repository
reference in the same change.

Question numbers are mutable queue positions, not permanent decision identities.
Code, canaries, and settled documentation must cite a stable named decision or
the governing guide section rather than an owner-question number. A settled
decision's durable identity does not change when this queue is pruned.

Psi representation and encoding design is delegated; human review is deferred
under [the current policy](source-rust/subsystems/compiler/psi/README.md#changes-to-psi).
Missing IR operations or a schema change needed for accepted behavior are
implementation work, not owner questions.

Before a proposed surface becomes an owner question, audit whether it is
implemented, whether any authored source uses it, and whether ordinary Omega
already expresses the customer. An unimplemented, unused spelling that adds no
capability beyond existing checked machines is retired rather than redesigned.
Hypothetical future utility does not by itself preserve syntax; a concrete
customer requiring a distinct capability may propose a new surface later.

Every `OWNER-BLOCKED` escalation must name an independently motivated product
requirement or credible external use case. Existing corpus use is not required.
A test, experiment, benchmark, or implementation task cannot be the sole
motivation, and machinery introduced only to support such work is removed or
kept non-authoritative rather than promoted into an owner decision.

Application ports, including Squalr, are implementation customers, not a separate
class of owner questions. Port shape, API adaptation, missing library operations,
and compiler rejections stay with the implementer under the existing contracts.
Escalate only a specific unresolved language, architecture, or trust rule, citing
the contracts that leave it open. The application may motivate that question;
its name or a workaround does not establish one. Do not ask the owner to approve
ordinary port choices or treat a workaround as permission to reduce acceptance.

Apply the same test to security machinery. Omega owns only claims it can
enforce at its actual compiler, package, and artifact boundaries. A proposal
that merely restates host operating-system, credential, transport, or operator
trust must be deleted or delegated to that owner rather than dressed as an
Omega guarantee. If the boundary or enforceable claim is genuinely ambiguous,
promote that narrow ambiguity here before adding machinery.

Bootstrap construction follows the owner's [variant mandate](bootstrap/MINIMIZATION.md).
Architecture exploration and implementation within that mandate are delegated.
Unresolved changes outside it belong in [OWNER_QUESTIONS_BOOTSTRAP.md](OWNER_QUESTIONS_BOOTSTRAP.md).
This file continues to own product-language questions.

Name the contracts checked and found silent. A question that cannot cite them
has not shown its decision is open. Specifications are organized by mechanism
while questions arrive by symptom, so the answering clause is routinely in a
document whose subject is not the question's: a containment rule sits with
activation inputs rather than with the vocabulary it confines, and an
instantiation rule sits with contract import rather than with the value class
it instantiates. A reviewer verifies those citations before the framing.

## Open questions

### 1. How should a freestanding UEFI OS loader bind its physical entry, firmware borrows, and post-exit handoff on `uefi_x86_64`?

- **Customer:** Cathedral's pure-Omega UEFI kernel (`source/kernel/boot/uefi/` in `CathedralOS/Cathedral`, passing Psi Stages 02–06 on current Omega as of Cathedral PR #66, 842 lowered machines / 13,373 kernel verifications) stops at Native 01 (`semantic-entry transport does not join the exact selected artifact, requirement and entry shape`) because `uefi_x86_64::ProgramEntry` recognizes only bundled `system::UefiPhysicalEntry`.
- **Contracts checked:** [UEFI entry and firmware handoff](wiki/spec/build/uefi_entry.md#returning-application-versus-os-handoff), [target slots and program entry](wiki/spec/build/entry_roots.md#slots), `source/library/system/uefi_x86_64_entry.omg`, `source/library/system/targets/uefi_x86_64/tables.omg`, `source/library/system/uefi_x86_64_handoff.omg`, `source-rust/subsystems/compiler/psi-to-native/targets/target/src/target_profile.rs`, and `source-rust/subsystems/compiler/psi-to-native/pipeline/01_admitted-native-inputs-to-target-bound-program/src/program_entry/published.rs`.
- **Ambiguity:** `entry_roots.md` pins `uefi_x86_64` to the bundled `system` package's `UefiApplication` / `UefiPhysicalEntry` schema, and `uefi_entry.md` states that a returning UEFI application and a non-returning OS-loader handoff have different lifecycles that cannot be inferred from the semantic `Unit` signature. However, `system/uefi_x86_64_entry.omg` defines only one `UefiPhysicalEntry` trait whose:
  1. `EfiSystemTable` stores `console_out: u64` and `boot_services: u64` as raw integers rather than typed firmware borrows `@'firmware EfiTextOutputProtocol` and `@'firmware EfiBootServicesTable`, with no native provider for `UefiFirmwareBootstrap` and no `handle_protocol` binding on `UefiBootServices`;
  2. `reaches` list is closed to `UefiBootServices + StandardOutput + ProgramImage + ExtentRootProvider + ProgramStorageEntry + UefiFirmwareBootstrap + UefiApplicationEntry`, excluding freestanding OS-loader effects (`PortIo`, `MachineControl`, `ResourceProfileSupply<Role>`, and OS-defined firmware protocols);
  3. signature omits `terminates?`, rejecting an OS loader that halts on unrecoverable post-exit failure or enters a non-returning kernel; and
  4. `ProgramStorageEntry::enter(image, initial_storage)` accepts only two extents, leaving no specified way to hand the pre-exit UEFI memory-map snapshot to the kernel if the adapter cannot write the handoff packet into `initial_storage` via `ResourceProfileSupply<Role>`.
- **Options:**
  1. **Add a target-owned UEFI OS-handoff contract in `system` (recommended):** Keep `UefiApplication` / `UefiPhysicalEntry` for returning UEFI apps, and add a distinct OS-handoff schema/slot on `uefi_x86_64` whose `EfiSystemTable<'firmware>` carries typed `@'firmware` table borrows (plus `handle_protocol` and `output_string` in `system`), permits `terminates?`, and explicitly supports OS-loader post-exit handoff (`PortIo`, `MachineControl`, and `ResourceProfileSupply<Role>` or a typed handoff buffer into `ProgramStorageEntry::enter`).
  2. **Allow Build-admitted freestanding entry schemas on `uefi_x86_64`:** Keep `system::UefiPhysicalEntry` for returning apps, and let an OS `build.omg` explicitly select a checked package-owned entry schema (such as `cathedral_uefi::UefiApplication<BootMemory>`) under an explicit freestanding target slot or subsystem.
  3. **Extend the single `system::UefiPhysicalEntry` strictly for pre-exit handoff:** Add typed `@'firmware` borrows, `handle_protocol`, and `terminates?` to `system::UefiPhysicalEntry`, keep `PortIo`/`MachineControl` out of the adapter, and define how the final UEFI memory map crosses `ProgramStorageEntry::enter` into the kernel.
- **Status:** Raised from Cathedral pure-Omega UEFI kernel migration (2026-12-02); awaiting Zac + Jarod ruling.

### 2. How should an independently compiled component or export establish provenance for a `FunctionFieldBinding` table supplied by its own startup/entry?

- **Customer:** Cathedral's standalone Omega userspace processes (`source/platform/libraries/user-runtime/`, `source/distribution/matrix/process/`, `source/distribution/applications/{background,colors,chooser,notes}/native/` in `CathedralOS/Cathedral`), where statically linked startup assembly (`entry.S`) passes a read-only 62-slot `Gate` function table to the compiled Omega export and the component has no dynamic library imports or Linux syscalls.
- **Contracts checked:** [function-table bindings](wiki/spec/build/foreign_bindings.md#function-table-bindings), [foreign shared-library exports](wiki/spec/build/foreign_bindings.md#foreign-shared-library-exports), [target slots and program entry](wiki/spec/build/entry_roots.md#entry-shape-and-arrival-bridge), and `source-rust/subsystems/compiler/psi-to-native/verification/native-bindings/function_field.rs` (`check_table_issuers` and `admits_table_issuer`).
- **Ambiguity:** `foreign_bindings.md` says existing admitted boundary and entry/handoff contracts must justify a function table's provenance and field-to-signature correspondence, and that program-constructed or entry-supplied tables remain valid when their contracts establish those facts. In the current native verifier, `admits_table_issuer` accepts only a `BoundaryRequirement` backed by `EvaluatedNativeBinding::Import(_)` or `EvaluatedNativeBinding::Syscall(_)`. It rejects a domain established by a physical entry (`UefiPhysicalEntry::enter` lending `@EfiSystemTable`) or by an exported component/shared-library entry (`omega_app_step(gate: @Gate in KernelGate, ...)` receiving a host/startup-supplied table), returning `native function table needs provenance from an admitted foreign issuer; a readable record alone cannot establish its function address`.
- **Options:**
  1. **Admit entry- and export-supplied table domains (recommended):** Extend `admits_table_issuer` (and the spec's provenance rule) so a domain whose `IssuedBy` issuer is an admitted physical entry contract or a Build-declared foreign export parameter satisfies function-table provenance, with the Build/export contract carrying the exact table-layout and correspondence commitment to the linker/loader.
  2. **Require an explicit Build-declared static-table / foreign-entry issuer binding:** Keep `admits_table_issuer` restricted to explicit native bindings, and add a `ForeignBinding` or export-parameter contract form that names the startup-supplied function table symbol/layout directly in `build.omg`.
  3. **Replace the startup `Gate` table with direct target syscall bindings:** Keep function-table provenance limited to `Import`/`Syscall` issuers, and require custom OS userspace targets (like Cathedral's `int 0x80` syscall ABI) to bind operations through a target-specific `ForeignBinding::Syscall` mechanism rather than a startup-supplied function table.
- **Status:** Raised from Cathedral standalone Omega userspace migration (2026-12-02); awaiting Zac + Jarod ruling.

### 3. Should Omega's persisted digests and host-approval interface adopt CNSA 2.0-aligned or algorithm-tagged hashes before 1.0?

- **Customer:** Downstream operators, federal/defense-industrial adopters, and long-lived projects that will check in `omega.lock` files, saved Psi artifacts, compiler requests, and `OMEGA_HOST_PACKAGE_LOCK_*` deployment scripts under Executive Order 14412 and NSA's December 2026 post-quantum guidance (`PP-26-4956`, CNSA 2.0 Table I: `SHA-384` or `SHA-512` for general-purpose hashing).
- **Contracts checked:** [admitted executable installation](wiki/spec/build/executable_installation.md#artifact-admission-and-boot), [compiler request](wiki/spec/build/compiler_request.md), [resolver security](wiki/spec/packages/resolver_security.md), [package lockfile README](source-rust/subsystems/package-manager/lockfile/README.md), `source-rust/application/src/saved_program.rs`, and `source/library/core/sha256/sha256.omg`.
- **Ambiguity:** `executable_installation.md` already requires cryptographic envelopes for artifact and boot signatures to be algorithm-tagged, variable-length, and hybrid-capable, and `resolver_security.md` already delegates Git/HTTPS/SSH transport to host tooling (so Omega owns no TLS, SSH, or asymmetric crypto stack). However, Omega's own persisted digest boundaries hardcode untagged 32-byte SHA-256:
  1. `compiler_request.md` fixes package-key and subject-commitment digests to 32-byte SHA-256 (`omega-package-key-identity-v1`, `omega.ocreq.subject.sha256.v1`);
  2. `omega.lock` stores bare 64-hex-digit (32-byte) digests with no algorithm tag; and
  3. the host-approval environment interface hardcodes `OMEGA_HOST_PACKAGE_LOCK_SHA256` with untagged hex (`saved_program.rs`).
  SHA-256 is not broken by quantum computers or recent cryptanalysis disclosures, but CNSA 2.0 specifies SHA-384 or SHA-512 for all classification levels. Changing untagged fixed-width digests or public environment-variable names after users adopt `omega` would force a breaking migration. (Internal Psi wire encoding follows whatever rule the owners settle here under delegated Psi policy.)
- **Options:**
  1. **Switch persisted commitments to SHA-384 (or SHA-512) and algorithm-tag public text/env interfaces before 1.0 (recommended if targeting zero-friction CNSA 2.0 adoption):** Move canonical digests in `compiler_request.md` and `omega.lock` to SHA-384 (or SHA-512, already provided by the existing `sha2` crate), rename `OMEGA_HOST_PACKAGE_LOCK_SHA256` to `OMEGA_HOST_PACKAGE_LOCK_DIGEST` accepting tagged values (`sha384:<hex>` / `sha512:<hex>`), and add `core::sha384` / `core::sha512` alongside `core::sha256` in `source/library/core/`.
  2. **Keep SHA-256 as the default hash, but algorithm-tag external/persisted surfaces now:** Retain SHA-256 digests for now (avoiding immediate churn in `compiler_request.md` vectors and internal 32-byte digest types), while changing `omega.lock` and `OMEGA_HOST_PACKAGE_LOCK_DIGEST` to use algorithm-tagged digests (`sha256:<hex>`, `sha384:<hex>`, `sha512:<hex>`) so a future hash upgrade does not break scripts or lockfile syntax.
  3. **Keep untagged SHA-256 until a concrete CNSA 2.0 customer requires migration:** Treat SHA-256 as sufficient for content/artifact integrity (128-bit post-quantum security) and defer hash agility to a future lockfile/request schema version, reserving PQC work for future artifact/release signing envelopes already covered by `executable_installation.md`.
- **Status:** Raised following NSA Cybersecurity Advisory `PP-26-4956` ("Immediate Actions to Push Toward Post-Quantum", 2026-12-02); awaiting Zac + Jarod ruling.

