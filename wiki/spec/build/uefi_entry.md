# UEFI entry and firmware handoff

Freestanding is an immutable target/provider property, not a source machine
kind. No hosted providers are ambient. The target supplies explicit firmware,
storage, device, scheduling, entry, and exit contracts; `build.omg` binds the
[semantic program entry](entry_roots.md) and selects provider slots. Cathedral—
not the compiler—owns its OS policies and lifecycle.

## Authored firmware definitions and adapters

UEFI follows the same source-owned platform rule as every other target. The
target package defines firmware data types, layout policies, calling policies,
constants, integrity checks, and bootstrap/handoff machines in ordinary Omega.
System Table, Boot Services, and Loaded Image geometry comes from checked
[layout plans](../layouts/plans.md), not a compiler-builtin firmware catalog.
Packages may keep those representations private; hiding details from application
code never requires compiler-owned types.

The compiler provides generic checking, evaluation, lowering, independent
evidence replay, and the target entry shell plus instruction/ABI primitives,
binding selected source contracts and admitted environment premises to generated
code. Independent replay verifies source-to-plan-to-realization correspondence—a
source digest alone is insufficient. Firmware policies have one source
definition; replay must never depend on a second copy inside the compiler.

Firmware leaves carry explicit validity, provenance, lifecycle, and behavior
assumptions. Table validation alone neither proves a pointer valid nor mints
firmware authority. Conversely, admitting those assumptions does not turn
parsing, allocation sequencing, retry loops, or status handling into compiler
primitives. Missing general capabilities are addressed generally rather than by
adding firmware intrinsics.

## Physical arrival and semantic roots

The `uefi_x86_64` target exposes two mutually exclusive Build-bound entry slots
over the UEFI 2.11 §4.1 arrival ABI (`EFI_IMAGE_ENTRY_POINT`, Microsoft x64
convention: `RCX` image handle, `RDX` System Table pointer, `RAX` status):

- `uefi_x86_64::ProgramEntry` binds a returning UEFI application
  (`UefiApplicationEntry::enter`) or a two-root semantic continuation
  (`UefiStorageEntry::enter`) behind the target's checked adapter.
- `uefi_x86_64::PhysicalEntry` binds a freestanding UEFI image or OS loader
  directly via `Build::bind(builder, uefi_x86_64::PhysicalEntry, |loader|::efi_main)`.

Both slots share the same generated physical shell, which switches from the
firmware stack to an image-backed private BSS stack sized to WCSU, saves return
state, and exposes `ProgramImage::retained_suffix_start()`. Binding
`uefi_x86_64::PhysicalEntry` makes the loader an ordinary installed external
root: its transitive `reaches` and `terminates?` follow `build.omg` dependency
ceilings and target supply instead of a closed adapter trait ceiling in
`system`. When loader and kernel live in one Omega program, the loader gathers
the memory map, exits Boot Services, establishes its storage grants, and calls
the kernel directly with typed arguments instead of serializing boot metadata
across `UefiStorageEntry::enter`.

The minimal physical arrival contract delivers:

- a linear `EfiBootSession in Active` holding the opaque `EFI_HANDLE` (`RCX`);
- a shared borrow `@EfiSystemTable in FirmwareArrival` (`RDX`), whose embedded
  pointer fields (`boot_services`, `console_out`, `runtime_services`,
  `configuration_table`, etc.) stay inert `address`/`Ptr<Value>` values rather than
  assumed non-null borrows; and
- a return value `EfiReturn in PreExitReturn` (`RAX`), produced only by
  consuming `EfiBootSession in Active` before any `ExitBootServices` attempt.

The physical arrival contract records pointer validity, alignment and lifetime,
paging/CPU regime, entry/exit control, and firmware lifecycle assumptions—an
ABI-compatible pointer or register layout establishes none of them. Raw pointer
fields inside `EfiSystemTable` grant no dereference or call authority; turning
an embedded pointer (such as `SystemTable.boot_services`, `console_out`, or
`runtime_services`) into a checked borrow follows
[freestanding table views](foreign_storage.md#freestanding-table-views)—an
admitted, domain-gated `Backed` region projected through
`|access|::view_backing` without `PointerFieldBinding`, target builtins, or
`Unsafe` in `system`—where the admitted contract, not a null check alone,
establishes pointee validity and lifetime.

For `uefi_x86_64::ProgramEntry`, the physical shell invokes the source-authored
target bootstrap adapter. That adapter validates arrival, installs
lifecycle-scoped providers, gathers root geometry and correspondence evidence,
and crosses the semantic installation edge (`UefiApplicationEntry::enter` for a
returning application with two `Backed` roots and a live console
output borrow, or `UefiStorageEntry::enter` for a two-root continuation). The
continuation receives only the schema's visible arguments—no implicit receiver,
context object, hidden firmware parameters, or system-table projection.

### Firmware API authority and storage grants

The physical entry contract establishes `EfiBootSession::Active` and
`EfiSystemTable::FirmwareArrival` via `Issuance::Only` in their `AccessPlan`, so
ordinary code cannot forge either domain by matching field values. Loaders and
adapters delegate firmware authority to subsystems by lending
`@'session EfiBootSession in Active` (or a qualified handle/table view tied to `'session`).
The target package owns minimal physical arrival types and phase-transitioning
Boot Services contracts (`return_to_firmware`, `ExitBootServices`, and the
`ExitRetry`-permitted Memory Allocation Services). Session transitions must be
non-bypassable: the raw `ExitBootServices` `FunctionFieldBinding` leaf stays
private to the owning session-transition boundary (or consumes the exact linear
`EfiBootSession` token directly), so neither direct calls nor Build selection
can invoke `ExitBootServices` while leaving `EfiBootSession in Active` live.
Ordinary packages define additional UEFI protocols (`SimpleTextOutput`,
`LoadedImage`, `GraphicsOutput`, `SimpleFileSystem`, `AcpiTable`, etc.) as
Build-admitted boundary traits gated on `@'session EfiBootSession in Active`, using
[function-table bindings](foreign_bindings.md#function-table-bindings) and
[freestanding table views](foreign_storage.md#freestanding-table-views).
Allocating or freeing pages, reading the memory map, and exiting Boot Services
reach `UefiBootServices`; calls to outbound firmware and grant providers add
their published effect rows.
[Initial-call authority](../resources/authority.md#initial-call-authority)

Firmware passes this invocation's image handle inside `EfiBootSession`. The
selected Loaded Image call establishes which mapping belongs to that handle.
Successful page allocation establishes exclusive custody of the returned pages,
and successful release returns that custody. One target package may implement
both lookup and allocation. Every storage grant must keep its own evidence for
the exact range, including when a helper forwards the pair. Provider and
invocation records retain inputs, postconditions, firmware phase, schema,
calling plan, continuation, and receipts.
[External roots and issuance](../resources/authority.md#external-roots-and-issuance)

Before introducing either complete root, the checked loader or adapter proves
both ranges fit their backing, are disjoint, and exclude the live stack and
retained state. On `ProgramEntry`, pre-installation failure calls no
continuation and returns moved bootstrap inputs; normal Unit return consumes
`EfiBootSession in Active` into `PreExitReturn` success. Crashes, traps, and
aborts never manufacture a return status.

Initial storage is a separately owned reserved region proved disjoint from the
image root or an admitted allocation. Image sections are subregions, not fresh
roots. Active stack, application state, and retained bootstrap state cannot hide
inside a forwarded whole region. A shared parent allocation must partition
cleanly, leaving one contiguous disjoint remainder when source receives one
`Backed` region.

## Stack contract

The closed UEFI x64 profile sets a canonical minimum of 128 KiB available stack
with 16-byte alignment, symbolic until target closure and part of observation
and artifact identity. Physical arrival separately admits that firmware meets
the profile; evaluating the constant proves no runtime backing.

Same-stack admission sums generated shell, live adapter frames, nested
program/provider WCSU, and the explicit target reserve, binding each term to its
checked or emitted producer. Alternatively, a checked stub may switch to private
Omega storage while saving firmware return state for a returning profile.
Numeric totals from another invocation or a private firmware ledger never
replace that evidence.

<a id="returning-uefi-firmware-services"></a>

## Returning application versus OS handoff

A returning `UefiApplication` bound to `uefi_x86_64::ProgramEntry` keeps
`EfiBootSession in Active` live, reclaims adapter allocations, and returns to
firmware by consuming `Active` into `EfiReturn in PreExitReturn`. An OS loader
bound to `uefi_x86_64::PhysicalEntry` follows three linear session phases (UEFI
2.11 §7.4 `ExitBootServices`):

| Phase | Linear state | Permitted operations |
| --- | --- | --- |
| Pre-exit | `EfiBootSession in Active` | Full Boot Services and boot-phase protocols borrowing `@'session EfiBootSession in Active`, pre-exit firmware return (`return_to_firmware` → `EfiReturn in PreExitReturn`), or the first `ExitBootServices` attempt. |
| Stale-key retry | `EfiBootSession in ExitRetry` | Entered when `ExitBootServices` fails (for example, stale map key). Because firmware may already have partially shut down other services, only UEFI Memory Allocation Services (`GetMemoryMap`, `AllocatePages`, `FreePages`, `AllocatePool`, `FreePool`) and retry `ExitBootServices` are legal—never arbitrary Boot Services or `return_to_firmware`. Exhausting retries or hitting an unrecoverable error halts, resets, or aborts (under `terminates?`). |
| Post-exit | `BootServicesExited in Exited` | Boot Services are permanently consumed; neither Boot Services calls nor `return_to_firmware` compile. The loader establishes its storage grants and enters its kernel directly with typed arguments. |

The target owns the returning application's semantic entry contract, where
`InstalledImageRegion` carries occupied, non-vacant `Region<ActiveVirtual,
ReadOnly, UnknownFill, base, length> in Backed` image backing and
`InitialVacantRegion` carries `Region<ActiveVirtual, ReadWrite, UnknownFill,
base, length> in Backed & Vacant`:

```omega
public boundary trait UefiApplicationEntry {
    machine enter(
        image: InstalledImageRegion,
        initial_storage: InitialVacantRegion,
        console_output: @EfiTextOutputProtocol
    ) reaches |process|::StandardOutput
      crashes Trap crashes Abort;
}
```

The adapter reads `ConsoleOut` (`EFI_SYSTEM_TABLE.ConOut`) from the invocation's
system table (`ConsoleOutHandle` names the separate device handle) and invokes
`UefiApplicationEntry::enter(image, initial_storage, console_output)`, lending
the protocol within `Active`. Build selects the output operation, and the
application passes that live receiver to
`TextOutput::output_string(console_output, @message)`.

For an OS handoff, a source-authored loader runs the bounded linear
`GetMemoryMap`/`ExitBootServices` loop under the target/provider contract:

1. Validate `EfiSystemTable` headers while holding `EfiBootSession in
   Active`. Failures before the first `ExitBootServices` attempt may return to
   firmware by consuming `Active` via `return_to_firmware`.
2. Allocate map-buffer storage and retain allocations, the live session,
   surviving-stack evidence, physical invocation, and remaining retries. Call
   `GetMemoryMap` to obtain a transaction-bound `EfiMemoryMapSnapshot` pairing
   the returned map bytes, descriptor stride, descriptor revision, and `MapKey`
   together, with every projection checked against the returned byte range.
3. Call `ExitBootServices` through the non-bypassable session boundary,
   consuming both the live `EfiBootSession` (`Active` or `ExitRetry`) and that
   exact `EfiMemoryMapSnapshot`. A stale-key failure retires that snapshot and
   returns `EfiBootSession in ExitRetry`—never `Active`—decreasing the measure
   only under `1 <= remaining`. In `ExitRetry`, call only Memory Allocation
   Services to obtain a fresh `EfiMemoryMapSnapshot` and retry
   `ExitBootServices`; exhaustion or non-stale errors retire the snapshot,
   cannot return to firmware, and halt, reset, or abort.
4. Success consumes `Active` or `ExitRetry` together with the audited
   `EfiMemoryMapSnapshot` into `BootServicesExited in Exited` paired with the
   finalized snapshot, transfers allocation custody, and keeps the final-map
   obligation for typed kernel entry.

No destructor hides this fallible protocol. Boot-scoped providers end, while
allocated storage keeps its occurrence lineage as custody moves to the program.
Post-exit physical RAM `Backed` claims ([core memory](../resources/memory.md))
follow one checked chain—`GetMemoryMap` → `EfiMemoryMapSnapshot` →
`ExitBootServices` → `BootServicesExited` → post-exit physical RAM
`Backed`—requiring both `BootServicesExited` and the matching finalized
snapshot rather than bare `(base, length)` integers or an uncoupled `MapKey`. Reserved, runtime, ACPI,
device, active bootstrap, and excluded ranges are never implicitly claimable.

Unlike `EfiBootServicesTable` (which resides in `EfiBootServicesData` and is
reclaimed at `ExitBootServices`), `EfiSystemTable` and
`EfiRuntimeServicesTable` reside in `EfiRuntimeServicesData` (UEFI 2.11 §4.3,
§7.4, §8.4). Physical-mode views of `EfiSystemTable` and Runtime Services
therefore survive `ExitBootServices` only until
`RuntimeServices::SetVirtualAddressMap` executes. `SetVirtualAddressMap` is a
one-shot linear phase boundary that consumes physical-mode runtime table and
session authority into a post-relocation virtual-mapping phase, invalidating
pre-relocation physical borrows and preventing a second relocation call.
Runtime Services survive only under that separate post-exit contract.

A bodyless handoff backed by a compiler-owned retry loop is not a complete
source implementation. Generated entry and stack switching belong to the
compiler; the protocol body uses ordinary calls, control flow, and custody
checks.

Never assume the firmware stack survives exit: switch to an accounted handoff
stack before the final attempt or prove the incoming stack's lifetime, keep its
claim through success, and expose only disjoint residual storage to source.

## Hardware preparation and reporting

Use ordinary checked [materialization](hardware_materialization.md) and
[interrupt obligations](interrupt_obligations.md)—not an IDT DSL or
compiler-owned OS tables. Stack and preemption choices drive concrete gate IST
placement and WCSU rather than being authored independently. Split IDT addresses
typically materialize after rebasing, while loader-consumed fields must fit
native relocations.

Where practical, reserve and validate table and stack placements before exit so
the post-exit critical sequence performs only mapping/stack transition,
visibility, prepared-root publication, checked table installation, and
finalization. Keep external interrupts disabled until the exception floor is
complete. On x86, publication leaves the mask unchanged, and selected work may
[enable interrupts](interrupt_obligations.md#enabling-interrupts-after-x86-table-publication)
once it establishes readiness and CPU controller authority. Check software
faults separately from any assumptions about NMI, machine checks or
hardware failure during each [installation interval](external_roots.md#scope-and-replay).

Reports bind selected requirements/providers, calling/state plans, admitted
environment facts, extent scopes, artifact/materialization/visibility
identities, external roots with reach/stack/nesting/version pins, instruction
footprints, and remaining authority debts. Installed-ledger snapshots are never
guessed build tables. [Executable installation](executable_installation.md)
independently owns boot authentication, AP artifacts, visibility, and
quiescence.
