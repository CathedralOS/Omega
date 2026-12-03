# UEFI entry and firmware handoff

Freestanding is an immutable selected target/provider property, not a source
machine category. No hosted providers are ambient. The target supplies its
explicit firmware, storage, device, scheduling, entry, and exit contracts;
`build.omg` binds the [semantic program entry](entry_roots.md) and selects
provider slots. Cathedral owns its OS policies and lifecycle, not the compiler.

## Authored firmware definitions and adapters

UEFI is not an exception to source-owned platform code. The selected target
package authors firmware data declarations, layout policies, calling policies,
constants, integrity checks, and bootstrap/handoff machines in ordinary Omega.
System Table, Boot Services, and Loaded Image geometry comes from checked
[layout plans](../layouts/plans.md), not a second firmware-field catalog built
into the compiler. Source packages may keep those representations private;
opacity to application code does not require compiler-owned definitions.

The compiler supplies generic checking, evaluation, lowering, and independent
evidence replay, plus the necessary target entry shell and instruction/ABI
primitives. It binds exact selected source contracts and admitted environment
premises to their generated realization. Independent replay must check the
source/plan/realization correspondence; a source digest alone does not establish
it. Firmware policies have one source definition; independent replay must not
depend on a separately authored Rust copy of that policy.

Firmware invocation leaves retain explicit validity, provenance, lifecycle,
and service-behavior assumptions. Authored table validation alone cannot prove
a pointer is valid or manufacture firmware authority. Conversely, admitting those
assumptions does not make ordinary parsing, allocation sequencing, retry logic,
or status handling compiler primitives. If a source implementation is blocked,
name the missing general capability on the execution board rather than expanding
a firmware-specific intrinsic.

## Physical arrival and semantic roots

Named decision: `uefi-physical-entry-session`, ratified 2026-12-03.

The `uefi_x86_64` target exposes two mutually exclusive Build-bound entry slots
over the same UEFI 2.11 §4.1 physical arrival ABI (`EFI_IMAGE_ENTRY_POINT`
under the Microsoft x64 convention: `RCX` image handle, `RDX` System Table
pointer, `RAX` status):

- `uefi_x86_64::ProgramEntry` binds a returning UEFI application
  (`UefiApplicationEntry::enter`) or a two-root semantic continuation
  (`ProgramStorageEntry::enter`) behind the target's checked adapter.
- `uefi_x86_64::PhysicalEntry` binds a freestanding UEFI image or OS loader
  directly via `Build::bind(builder, uefi_x86_64::PhysicalEntry, |loader|::efi_main)`.

Both slots share the same generated physical shell, which switches from the
incoming firmware stack to an image-backed private BSS stack sized to WCSU,
saves return state, and exposes `ProgramImage::retained_suffix_start()`.
Binding `uefi_x86_64::PhysicalEntry` makes the loader an ordinary installed
external root: its transitive `reaches` and `terminates?` obey `build.omg`
dependency ceilings and target supply rather than a closed physical-adapter
trait ceiling in `system`. When the loader and kernel live in the same Omega
program, the loader collects the memory map, exits Boot Services, establishes
its storage grants, and calls its own kernel directly with typed arguments
rather than serializing boot metadata across `ProgramStorageEntry::enter`.

The target's minimal physical arrival contract carries:

- a linear `EfiBootSession in Active` (holding the opaque `EFI_HANDLE` in `RCX`);
- a shared borrow `@EfiSystemTable in FirmwareArrival` (`RDX`), whose embedded
  pointer fields (`boot_services`, `console_out`, `runtime_services`,
  `configuration_table`, and so on) stay inert `address`/`Ptr<T>` values
  rather than pre-assumed non-null borrows; and
- a return value `EfiReturn in PreExitReturn` (`RAX`), which can be produced
  only by consuming `EfiBootSession in Active` prior to any `ExitBootServices`
  attempt.

The physical arrival contract retains pointer validity, alignment and lifetime,
the paging/CPU regime, entry/exit control, and firmware lifecycle assumptions.
An ABI-compatible pointer or register arrangement establishes none of these.
Raw pointer fields inside `EfiSystemTable` grant no dereference or call
authority; turning an embedded firmware-table pointer field (such as
`SystemTable.boot_services`) into a checked borrow follows the
[provider-owned views contract](foreign_storage.md#provider-owned-views-and-completion),
where the admitted boundary contract—not a null check alone—establishes
pointee validity and lifetime.

For `uefi_x86_64::ProgramEntry`, the generated physical shell invokes the
source-authored target bootstrap adapter. The adapter validates arrival,
installs lifecycle-scoped providers, obtains root geometry and correspondence
evidence, then crosses the semantic installation edge (`UefiApplicationEntry::enter`
for a returning application, supplying two `Extent in Granted` occurrences and
a live console output borrow, or `ProgramStorageEntry::enter` for a two-root
semantic continuation). The source continuation receives only the semantic
schema's visible arguments. There is no optional automatically provisioned
receiver or context object, and the continuation does not receive hidden
firmware arguments or project the private system table.

### Firmware API authority and storage grants

The installed physical entry contract establishes `EfiBootSession::Active` and
`EfiSystemTable::FirmwareArrival` via `Issuance::Only` in their `AccessPlan`.
Ordinary code cannot mint either domain by constructing equal fields. A loader
or adapter delegates firmware authority to a subsystem by lending
`@'p EfiBootSession in Active` (or a qualified handle/table view tied to `'p`).
The target package owns the minimal physical arrival types and the
phase-transitioning Boot Services contracts (`return_to_firmware`,
`ExitBootServices`, and the `ExitRetry`-permitted Memory Allocation Services);
ordinary packages author any additional UEFI protocols (`SimpleTextOutput`,
`LoadedImage`, `GraphicsOutput`, `SimpleFileSystem`, `AcpiTable`, and so on)
as Build-admitted boundary traits gated on `@'p EfiBootSession in Active`,
using [function-table bindings](foreign_bindings.md#function-table-bindings)
and [provider-owned views](foreign_storage.md#provider-owned-views-and-completion).
Allocating or freeing pages, reading the firmware memory map, and exiting Boot
Services publish `UefiBootServices` reach; calls to outbound firmware and
grant providers contribute their published effect rows.
[Initial-call authority](../resources/authority.md#initial-call-authority)

Firmware supplies the image handle for this invocation inside `EfiBootSession`.
The selected Loaded Image operation establishes which mapping belongs to that
handle. A successful page allocation establishes exclusive custody of the
pages returned by that call. A successful release returns that custody. A
single target package may implement both lookup and allocation. Each storage
grant must retain its own evidence for the exact range, including when a
checked helper forwards the pair. The provider and invocation records retain
the inputs, postconditions, firmware phase, schema, calling plan, continuation
and receipts.
[External roots and issuance](../resources/authority.md#external-roots-and-issuance)

Before introducing either complete root, the checked loader or adapter proves
that both ranges fit their backing, are disjoint and exclude the live stack
and retained state. On `ProgramEntry`, failure before installation calls no
continuation and returns all moved bootstrap inputs; normal Unit return maps
to `PreExitReturn` success by consuming `EfiBootSession in Active`. Crash,
trap, or abort does not manufacture a returning status result.

Initial storage is a separately owned reserved region proved disjoint from the
image root or an admitted allocation. Image sections are subextents, not fresh
roots. Active stack, application state, or retained bootstrap state cannot hide inside
an extent forwarded whole. A shared parent allocation must partition exactly,
leaving one contiguous disjoint residual when source receives one `Extent`.

## Stack contract

The closed UEFI x64 profile supplies a canonical target-semantic minimum of
128 KiB available stack with 16-byte alignment. It remains symbolic until
target closure and participates in observation/artifact identity. Physical
arrival separately admits that the actual firmware invocation meets the
profile; evaluating the constant proves no runtime backing.

Same-stack admission includes generated shell, live adapter frames, nested
program/provider WCSU, and the explicit target reserve. Each term binds its
actual checked or emitted producer. Alternatively, a checked stub may switch
to privately provisioned Omega storage while retaining firmware return state
for a returning profile. Numeric totals from a different invocation or private
firmware ledger cannot replace that exact evidence.

<a id="returning-uefi-firmware-services"></a>

## Returning application versus OS handoff

A returning `UefiApplication` bound to `uefi_x86_64::ProgramEntry` keeps
`EfiBootSession in Active` live, reclaims adapter-owned allocations, and
returns to firmware by consuming `Active` into `EfiReturn in PreExitReturn`.
An OS loader bound to `uefi_x86_64::PhysicalEntry` has a distinct lifecycle
governed by three linear session phases (per UEFI 2.11 §7.4 `ExitBootServices`):

| Phase | Linear state | Permitted operations |
| --- | --- | --- |
| Pre-exit | `EfiBootSession in Active` | Full Boot Services and boot-phase protocols borrowing `@'p EfiBootSession in Active`, pre-exit firmware return (`return_to_firmware` → `EfiReturn in PreExitReturn`), or the first `ExitBootServices` attempt. |
| Stale-key retry | `EfiBootSession in ExitRetry` | Entered when `ExitBootServices` fails (for example, stale map key). Because firmware may already have partially shut down non-memory-allocation services, only UEFI Memory Allocation Services (`GetMemoryMap`, `AllocatePages`, `FreePages`, `AllocatePool`, `FreePool`) and retry `ExitBootServices` are permitted. Neither arbitrary Boot Services nor `return_to_firmware` are permitted; exhausting retries or hitting an unrecoverable error halts, resets, or aborts (permitted by `terminates?`). |
| Post-exit | `BootServicesExited in Exited` | Boot Services are permanently consumed. Neither Boot Services calls nor `return_to_firmware` can compile. The loader establishes its storage grants and enters its kernel directly with typed arguments. |

The target owns the returning application's semantic entry contract:

```omega
public boundary trait UefiApplicationEntry {
    machine enter(
        image: Extent in Granted,
        initial_storage: Extent in Granted,
        console_output: @EfiTextOutputProtocol
    ) reaches |process|::StandardOutput
      crashes Trap crashes Abort;
}
```

The adapter obtains `ConsoleOut` from the invocation's system table. UEFI
spells the protocol pointer `EFI_SYSTEM_TABLE.ConOut`. The separate
`ConsoleOutHandle` field names the device handle. The adapter calls
`UefiApplicationEntry::enter(image, initial_storage, console_output)` and
lends the protocol for that call within its `Active` firmware phase. Build
selects the output operation. The application supplies the live receiver
when it calls `TextOutput::output_string(console_output, @message)`.

For an OS handoff, an ordinary source-authored loader implements the bounded
linear `GetMemoryMap`/`ExitBootServices` cycle under the selected
target/provider contract:

1. Validate `EfiSystemTable` header fields while holding `EfiBootSession in
   Active`. Failures before the first `ExitBootServices` attempt may return to
   firmware by consuming `Active` via `return_to_firmware`.
2. Acquire explicit map-buffer storage and retain allocations, the live
   session, surviving-stack evidence, physical invocation, and remaining
   attempts. Read the map using its returned descriptor stride/version and
   retain the exact snapshot and map key; every projection fits the returned
   byte range.
3. Attempt `ExitBootServices`, consuming `Active` (or `ExitRetry` on a retry).
   A stale-key outcome retires that snapshot and returns
   `EfiBootSession in ExitRetry`—never `Active`—decreasing the measure only
   under `1 <= remaining`. In `ExitRetry`, the loader may call only Memory
   Allocation Services to obtain a fresh map and retry `ExitBootServices`.
   Exhaustion or a non-stale error in `ExitRetry` cannot return to firmware
   and halts, resets, or aborts.
4. Success consumes `Active` or `ExitRetry` and the final map into
   `BootServicesExited in Exited`, transitions allocation custody, and retains
   the final-map obligation for direct typed kernel entry.

No destructor conceals that fallible protocol. Boot-scoped providers end;
already allocated storage preserves its occurrence lineage while custody
passes to the program. New physical-memory claims require final-map, successful
exit, and target-policy evidence. Reserved, runtime, ACPI, device, active
bootstrap, and otherwise excluded ranges are not implicitly claimable. Runtime
Services survive only under their separate post-exit contract.

A bodyless handoff declaration backed by a compiler-specific retry-loop
realization is not the completed source implementation. Generated entry and
stack-transition mechanics remain compiler responsibilities; the protocol
body uses ordinary machine calls, control flow, and custody checking.

The incoming firmware stack is not assumed to survive exit. Switch to an
accounted handoff stack before the final attempt or establish the incoming
stack's required lifetime. Retain its claim through success and expose only
disjoint residual storage to source.

## Hardware preparation and reporting

Use ordinary checked [materialization](hardware_materialization.md) and
[interrupt obligations](interrupt_obligations.md), not an IDT language or
compiler-owned OS tables. Stack/preemption selection drives both concrete gate
IST placement and WCSU; these cannot be independently authored facts. Split IDT
addresses normally materialize after rebasing, whereas loader-consumed fields
must fit native relocation forms.

Where practical, reserve and validate final table/stack placements before exit.
The post-exit critical sequence then performs only required mapping/stack
transition, visibility, prepared-root publication, checked table installation,
and finalization. External interrupts remain disabled until the complete
exception floor exists. On x86, publication preserves the mask. The selected
work may [enable interrupts](interrupt_obligations.md#enabling-interrupts-after-x86-table-publication)
once it establishes readiness and controller authority for the current CPU.
Software-fault-free claims retain explicit platform
assumptions; they do not prove NMI, machine-check, or physical failure absent.

Reports bind selected requirements/providers, calling/state plans, admitted
environment facts, extent scopes, artifact/materialization/visibility identities,
external roots with reach/stack/nesting/version pins, instruction footprints,
and remaining authority debts. Installed-ledger snapshots are not guessed
build tables. [Executable installation](executable_installation.md) owns boot
authentication, AP artifacts, visibility, and quiescence independently.
