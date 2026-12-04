# Admitted executable installation

Omega has no general executable-memory capability, raw bytes-to-code cast, JIT, or self-modifying code. An immutable reusable `Artifact` becomes eligible only through the sealed `Artifact::AdmittedExecutable` qualification, binding exact content, identity, relocations, required evidence, footprint, and placement plan. Packages cannot self-grant it, and mutation destroys it.

Installation means placing a native component in memory and marking its code executable. Ordinary compilation needs no receiving policy and grants no install or execute authority; the application or loader decides publisher trust under its own [admission policy](permissions.md#artifact-production-versus-receiver-admission).

## Placement lifecycle

These stages are semantic states, not prescribed generic type names:

| Transition | Required result |
| --- | --- |
| Canonical decode plus receiver contract/evidence admission | Immutable admitted artifact. |
| Linear `CodePlacement` (write, no execute) plus borrowed artifact | Materialized sections and relocations. |
| Freeze | Immutable readable, non-executable placement. |
| Validate final bytes and footprint | Validated placement bound to those exact bytes and authority. |
| Installer provider and visibility completion | Linear installed code, readable and executable. |

Materialization borrows the artifact without consuming it. Placement is linear: validation never transfers to other bytes or spends twice, though a receiver may reuse validation evidence for the same bytes and placement. Installation consumes the validated placement, and failed transitions return every input. Content, proof, and final-byte [commitments](../resources/authority.md#evidence-identity-and-reports) are distinct domain-framed strong digests; compact values are report keys, while exact bytes and placement evidence remain available for acceptance checks.

Materialization resolves only sealed entry/data identities into a private copy. Installation then validates W^X, cache/ordering and instruction-fetch visibility, and audience in one contracted provider call, scoping artifact, placement, and audience together. `CodePlacement` composes physical/virtual extent authority and constraints—not a parallel authority family or replaceable dispatch binding. Requirement binding happens separately later.

Every path to execute permission obeys this lifecycle. Translation providers need admitted-artifact provenance; checked assembly keeps the same installation authority and reach obligations. Device firmware, GPU, and NIC uploads belong to device providers, not host executable artifacts. Secondary-processor startup uses an explicitly selected, consumer-owned boot-protocol provider; any trampoline must be compiler-produced admitted executable content, never runtime-generated host code. Low-memory placement and vector geometry belong to that provider's contract, not every startup mechanism. The compiler checks entry, installation, and custody without owning processor discovery or boot protocols; [startup and completion](external_roots.md#secondary-processor-startup) separate dispatch, confirmed arrival, and safe release.

## Visibility and retirement

| Audience | Gate |
| --- | --- |
| Dormant or local target | Local installation completion. |
| Future remote fetcher | Visibility completion before entry. |
| Possible active executor | Component replacement and quiescence. |

Visibility enables future entry; quiescence enables retiring live code. They are distinct facts, never interchangeable. Patching live code replaces admitted fragments at declared sites via the replacement path. Installation reports `HardwareEnforced` or `ConventionOnly` W^X and rejects `Unsupported` providers. Synchronous visibility may suspend under its contract; nonblocking completion needs an explicit provider protocol.

Retirement binds the installed realization and proves quiescence, execute removal, restored write authority, and provider completion facts before returning placement. Incomplete drain leaves realization and receipt quarantined, and stale-entry faults present that exact opaque context rather than a compact report ID. Installed roots borrow installed code, blocking reclamation while entry stays possible ([component publication](component_publication.md)).

## Control-flow integrity

Blocking code injection does not constrain forward-edge jumps inside admitted code. Indirect calls need sealed requirement-compatible entry references/descriptors preserving satisfier and contract identity; component boundaries use bindings, not exported local descriptors. Return integrity derives from memory safety, sufficient WCSU, and compiler-owned live/parked control state unaddressable by source. Assembly retains stack/control effects; opaque providers need admitted call/state exits or hardware isolation. Missing evidence rejects. Independent final-byte transfer checks and hardware hardening add assurance without replacing these rules.

## Artifact admission and boot

The canonical native component container has bounded length-delimited tables, checked arithmetic/ranges, non-overlapping regions, a closed relocation set, and required contract/footprint sections. It forbids constructors, scripts, ambient imports, recursive metadata, and permissive semantic extensions. Informational sections grant no authority; meaning/trust-bearing sections are mandatory. A UEFI PE/COFF envelope is not the component format.

A receiver may trust an accepted producer to skip selected checks, but never sealed admission, final-byte/placement validation, footprint checks, or W^X.

Decoding and structural checks yield only an immutable candidate; admission is separate. Exact content and normalized semantic promises define identity, never presentation order or informational sections. Backend translation rejects target or relocation mismatches atomically.

At boot, the receiver decides how to trust the initial installer; recording a boot image's identity grants no installation authority. The installer applies the same admission and placement rules to every later component.
