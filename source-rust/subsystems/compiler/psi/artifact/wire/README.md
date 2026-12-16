# Psi wire format

The wire codec serializes a [Psi program](../../../../../../wiki/spec/terminal-psi/product.md) to bytes and validates the structure of any program it reads. The [encoding specification](encoding.md) defines the canonical format and section layout; operation payloads currently live in the vocabulary reference.

This crate reads and writes complete programs, validates decoded records, computes fingerprints and handles companion sections. The [artifact codec](../codec/README.md) seals each program with its bytes and manifest. The optimizer and native structural catalog read structural domain, access plan and quotient bytes directly from [declaration encoding](../declaration-encoding/src/lib.rs), so complete artifacts and the native compiler share one field layout.

[lib.rs](src/lib.rs) exposes the public API. Start with the file for the operation you need:

- [semantic_module.rs](src/semantic_module/semantic_module.rs) handles canonical ordering,
  representation checks, encoding, decoding and semantic identity.
  The `*_wire` files under [codecs/](src/codecs/mod.rs) encode individual payloads. [foundation_validation.rs](src/foundation_validation/foundation_validation.rs)
  checks representation structure and passes the complete module to the shared
  [content verifier](../../semantics/src/structural/content_transformations/content_transformations.rs). [wire_fields.rs](src/codecs/wire_fields.rs) defines fields used only in complete programs.
- [closed_types.rs](src/verification/closed_types.rs) lists the closed integer types a
  complete encoding keeps.

Under the [Psi product contract](../../../../../../wiki/spec/terminal-psi/product.md#publication-and-separate-consumption),
a host may reuse checker verdicts when it trusts the producer of those exact
bytes. Canonical decoding confirms only valid encoding and structure—not true
claims or permission to run—so the receiver does not rediscover theorems or
replay proof evidence records.

The codec carries proof evidence bytes inside mathematical proof terms and indexed
theorem roots, including `PSICORE` framing. Keep those encodings canonical;
they grant no permission on load. The local proof kernel and the interpreter's
closed evaluation stay separate from wire transport.

The [implementation plan](../../../../../../wiki/drafts/designs/psi_claim_admission.md)
separates canonical structural checks from execution-only preparation.
Decoding currently also runs module-foundation and dynamic-result analyses,
including descriptor and proof-implication checks. The split keeps structural
validation at decode time, moves execution-only work to preparation and reuses exact
results. Shared input and total-work budgets must cover these paths; per-query
caps alone cannot bound loading cost.

The remaining modules under [sections.rs](src/sections.rs) encode manifest, debug, Section 6 interface summaries (`PSISUM\0\0` / `PSIMOD\0\0`), and optimization sections.
The [shared encoding error](../declaration-encoding/src/error.rs) reports failures for both declaration fields and complete programs.
Never infer one section's identity from another section's version.

Version markers live beside their consumers: semantic format in [semantic_module.rs](src/semantic_module/semantic_module.rs),
vocabulary in [VocabularyMarker](../../identities/program/identity.rs),
[codec.rs](../codec/codec.rs), and manifest in
[sections.rs](src/sections.rs). Installation section commitments are separate from
semantic identity and grant no installation rights.
The [module wire decoder](src/codecs/module_wire/module_wire.rs) rejects incompatible markers.
Source-lowering tests check semantic round trips without copying a changing
wire-version number.

Scalar declarations encode their exact qualification-set identity. The semantic
module stores the predicate- and route-free domain catalog, canonical
nonempty sets, and exact introduction or erasure edge positions. Zero names the
bare set, not a missing legacy field. Changing any definition, value set or cast changes semantic
identity; decoding never infers domain membership from the scalar payload.

Bounded integer fields store their fixed integer type and both full-width inclusive
endpoints. The decoder rejects invalid types or endpoints, reversed bounds and erased bounded
fields. Their declaration bytes contribute to semantic identity: matching
layout does not make distinct ranges interchangeable.

Integer and Boolean structural field reads encode the source root, the
counted canonical type path, and the final declaration-local field ID. An
empty path means a direct read; every step is a record field ID, and the decoder rejects case or
fixed-index steps here. Every step contributes to semantic bytes and
proof equations; decoding never fills in a missing path.

Scalar case construction encodes the selected case and its full field list
in declaration order. Each field binds an evaluated scalar value and, for a bounded integer
field, its declared range requirement. Case, operand and requirement
identities all contribute to semantic identity; an empty field list represents the
payloadless form. Encoding proves nothing: source checking proves range facts,
receiver checks verify structural match, and the host reuses source verdicts only when it trusts the producer.

## Observation profile

A consumer can reconstruct the static observer from a validated Psi module or a
saved artifact. The profile starts with its domain tag, schema version,
vocabulary and nonzero module fingerprint, followed by the entry signature and
ordered site groups for crashes, boundary routes, trapping primitives, ordinary
events and external termination. Verification decodes the supplied bytes into
typed rows, independently rebuilds the module's profile and compares every
row group and canonical byte sequence. Agreement identifies the
observer, though proving equivalent execution requires further evidence.

The codec rejects operations and schemas whose observations it cannot describe.
The inspection CLI writes and checks profiles on request.
[Observation contract](../../../../../../wiki/spec/terminal-psi/observations.md) ·
[Profile verification](src/observation_profile/observation_profile.rs) · [CLI](../../../../../application/README.md#command-surface)

## Current-only decoding

The module decoder accepts only the current semantic format and vocabulary
markers and rejects any other marker or mismatched pair
before reading the module body. Every current list is required; the decoder
never fills in missing rows or migrates older files. Proof, envelope and
installation markers version independently. Current evidence-bearing
forms remain carried and canonically decoded.

Decoding checks only canonical form and structure, which suffices for inspection.
The lowered-form checker judgments needed for execution (structural
memberships, external-completion providers and dynamic view results) run once in
`sealing::prepare_received_execution` when the receiving host
approves a received module to run.

Foundation validation still rejects a move or leaf copy whose result keeps a
domain its source no longer holds at that point. Because a prior call or store
can revoke a domain fact, `structural_qualifications::validate`—which compares
only declared place domains—misses it;
`terminal_semantics::descriptor_results::validate_transfer_source_memberships`
replays the machine up to the transfer to check it.

Run the codec's tests with:

```sh
mbx test -p terminal-codec --lib < /dev/null
```
