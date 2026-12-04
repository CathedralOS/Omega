# Codecs and format policies

Encoding, decoding, and validation are ordinary checked library operations. A
format package publishes its [layout plan](plans.md), codec traits,
realizations, and trust evidence. Implementations may be hand-written or
generated from a validated plan; the compiler checks both against the same
conformance rules.

Decision `standard-fallible-representation-conversions` (2026-10-27): core
defines the common conversion traits, and representation packages supply
explicitly selected implementations. Core or system may ship a C policy, while
protobuf and other formats can live in third-party packages; none of their names
are compiler built-ins. Fixed-memory layout and variable-length wire encoding
have different capabilities even when both expose a library family such as
`CLayout<T>` or `ProtoLayout<T>`.

## Representation conversions

The standard trait `TryFrom<Source, Destination, Error>` defines a checked
conversion returning `Result<Destination, Error>`. Both endpoints are explicit
complete types—there is no implicit `Self`, data subject, or visible-implementation
search. Full-conversion families provide selected conversions to and from their
semantic type `T` under stated resource and value preconditions. To/Into helpers
delegate to that same selected implementation instead of defining a competing
map.

The standard `Representation` trait groups those selected conversions and their
agreement laws with explicit error and resource contracts. A named
implementation supplies this map; the storage data type does not satisfy the
trait on its own, and fixed geometry alone neither satisfies `Representation`
nor authorizes a decoder. Generic callers require the selected map and its
public guarantees rather than inferring a conversion from a layout name or a
plan machine.

Buffers, allocator state, work sponsorship, and output custody are explicit
inputs. A buffered or allocating conversion takes them in its source request or
uses a correspondingly parameterized codec trait. The simple source-to-result
form grants no ambient allocator, hidden capture environment, or host-service
access. On failure, the conversion retains or disposes of borrowed and owned
inputs under its declared custody contract and never exposes an unestablished
destination as valid. In-place failure and partially written output follow the
codec's documented contract.

The common interface is fallible because generic callers cannot assume success.
A selected conversion may also expose an infallible `From` convenience only when
totality is proved for every admitted input under its full preconditions. It
delegates to the same implementation; the compiler may remove a proved-unreachable
error path, never assume one away. Calls and foreign boundaries never perform
silent layout coercion.

A full conversion contract requires real coverage, not just signatures:

- supported values encode when given the declared resources;
- valid representations decode to established values;
- malformed or nonrepresentable inputs fail; and
- the selected round-trip or preservation law holds.

Returning Unsupported for every input does not satisfy this contract.
Geometry-only, sparse, read-only, and write-only policies still work for their
actual capabilities without claiming full bidirectional conversion.

A representation author writes generic reading/materialization and
writing/encoding rules once. [Typed reflection](../language/reflection.md) and
ordinary specialization elaborate the authorized fields, active cases, and
callbacks for each supported `T`. Cross-representation adapters compose through
semantic `T` rather than needing a separate adapter per pair. Optimizers may
drop intermediate storage only while preserving behavior, custody, effects, and
failure contracts. The compiler rejects unsupported members with the exact field
or case and missing operation; it never skips a member silently. Semantic field
changes, historical migrations, and custom normalization still need explicit
selected rules. Generated source text, macros, format-specific derive
operations, and spelling-based proof rules are not the mechanism, and
specialization alone creates no new trust class.

Raw bytes are not an established `T`. A carrier's physical geometry and its
value-validity facts are separate; checked construction or conversion
establishes validity before any API relies on it. Exclusive byte writes and
deferred establishment follow the existing invariant-window and restoration
rules. Layout names grant neither backing nor authority. Variable-length
representations need an explicit encoded extent and owned or borrowed storage
with ordinary lifetime and allocation rules; they do not become fixed-size or
addressable C records.

If ProtoLayout names protobuf, its library must implement and document
protobuf's actual field-number, wire-type, presence, unknown-member, and
compatibility rules. The compact-binary policy below is a different format, not
a protobuf synonym. This decision installs or implements no arbitrary community
format.

## Agreement and trust

A concrete codec conformance proves its public agreement laws, including the
current-shape law `decode(encode(value)) == value` where the codec contract
requires it. Historical migration belongs to the format lineage and composes
outside that law.

| Realization | Trust classification |
| --- | --- |
| Authored or generated body independently checked against the public requirement | Derived. |
| Generator accepted as correct by construction | Admitted, naming the compiler as trusted party. |
| Opaque foreign realization | Admitted, naming its provider. |

Artifacts record the normalized plan, requirement identity, realization origin,
trust class, and evidence independently. Generated origin does not confer
derived trust. `Derived` requires independently checked evidence proving the
public contract for every input it covers, tied to the exact codec realization
and schema. Differential probes over selected values and malformed frames are
regression checks, not a general proof; reporting their finite scope does not
qualify a realization as `Derived`. Without sufficient agreement evidence, a
generated realization stays `Admitted`, naming the compiler as the trusted
party.

## Boundary establishment

Inbound code receives raw bytes or inert pointers under a boundary contract,
validates or materializes the selected representation, establishes proven
predicates and any separately authorized qualification, and then exposes Omega
values or checked borrowed views. A validator establishes a predicate only
because its checked contract proves it; user code cannot forge a valid payload
without that proof. Decoding alone proves no trust, authority, or device
correspondence.

Outbound code forgets facts or runs an explicit encoding or conversion before
crossing the boundary. A provider's foreign representation does not alter
ordinary application types. [Recasts](recasts.md) preserve representation; they
cannot fabricate stronger validity or replace executable conversion.

## Policy selection and durability

A codec call uses the exact implementation selected by its representation
application, or names one explicitly. Domain qualification does not pick storage
geometry or encoding policy. Adding an unrelated import or conformance cannot
change candidate meaning; callers invoke third-party conformances by name, never
by visible-conformance search.

Durability and self-description belong to the normalized plan and its consuming
API contract, not semantic domains on arbitrary bytes. A durable store may
require stable identity and reader-tolerance guarantees; an ephemeral cache may
choose a policy without them. Channel and store compatibility checks must join
published schemas, plans, historical shapes, and migrations; a single codec
round-trip law does not imply compatibility.

## Presence and representation

A missing required field is invalid. An omitted `Optional<T>` field decodes as
`None`; omission is its canonical encoding, while `Some(value)` encodes the
field and value. A new required semantic value needs an authored migration, not
an implicit wire default. Exact arrays hold their exact declared count;
bounded-live-length, growable owned, and borrowed sequences keep their own
length, allocation, loan, and work obligations.

Home-layout facts define case encodings and the meaning of zero storage; under
[home-layout realization](plans.md#home-layout-realization), case identity need
not occupy a separate discriminant. Stable case identities do not choose those
encodings. A representation-sensitive API states the relationship it needs as an
ordinary checked obligation. The `Optional<T>` home-representation rule that
zero means `None` is separate from the codec's omission rule. The compiler
rejects a layout that violates an authored representation obligation where that
obligation is declared.

## Unknown members and remainder custody

`StrictDecode<Policy, Value>` validates the entire input and rejects unknown
fields or cases. `ProjectingDecode<Policy, Value>` validates known members and
drops unknown ones. `PreservingDecode<Policy, Value>` keeps unknown members for
relay. These are distinct normalized traits, not an unrecorded decoder option.
`DecodeResult<T>` is the fail-closed result sum; preserving decode returns
`DecodeResult<Relayed<T>>`.

`Relayed<T>` separates its validated value from an `OpaqueWireRemainder` binding
the producing codec identity and a codec-private envelope holding the exact
unknown-member bytes and their relay-ordering sidecar. Facts about `T` describe
only the known validated value. Opaque means uninterpreted, not confidential or
unforgeable. A zero-copy remainder or decoded view keeps a loan on the input
buffer; an owned copy carries explicit allocation and resource obligations.
Packed-varint decoding cannot substitute a borrowed scalar view for a required
owned or caller-provided mutable destination.

## Historical lineages and migration

Published historical shapes are immutable ordinary declarations. Independent
lineages may share carriers without sharing migration edges.
`FormatMigration<Lineage, Old, New>::migrate` selects an explicitly bound
checked conversion for that exact lineage and pair of shapes without adding
intrinsic version identity to either type. Reverse and fallible conversions are
separate traits; an upgrade promises neither reversibility nor a downgrade.
Changing a field's semantic domain is a type change even with the same carrier.

Decode policies handle unknown eras explicitly: reject, preserve, negotiate, or
follow another contracted choice. Exhaustive matching checks known cases, but a
wildcard does not prove every known era has a migration route; proving
completeness requires the selected migration evidence. Generators may traverse
schemas, but they do not choose persistent fields, atomic snapshots, or
migration meaning.

## Compact binary policy

The `compact_binary` grammar begins with its policy discriminator and writes
fields in ascending stable-identity order. Integers use canonical minimal
unsigned LEB128 groups, with zigzag encoding for signed values; Booleans encode
as exactly `0` and `1`. Nested records are length-delimited, and decoding must
end at the exact declared sub-region boundary. Every read is bounds-checked.

The strict decoder returns `Invalid` on malformed values, unexpected identities,
truncation, range violations, or noncanonical encodings. That verdict is
authoritative; partially written output fields and consumed-byte counts are
unspecified. `Sound` establishes every destination carrier and declared field
domain. Generated origin does not prove this contract; an unverified generated
realization remains compiler-admitted.
