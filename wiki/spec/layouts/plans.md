# Layout policies and plans

[Machine values](../language/machine_values.md) and
[some packages](../language/some_packages.md) use uniform descriptor/reference
fields in their borrowed representation. A layout cannot inline an unknown
witness, vary field offsets by that witness, or reinterpret descriptor bits as
type authority. Adding admissible call targets or witnesses changes neither the
semantic global roster nor the package layout; ordinary code/state dependencies
and boundary-layout contracts still apply.

Data declarations define semantic structure, never an ambient storage layout. A
storage declaration or parameter chooses a representation for that structure.
Library-authored policies compute its geometry, and one general compiler
mechanism validates and applies the result. No format name receives special
compiler recognition.

Firmware structures follow the same rule: their target package supplies data
and layout policies, and the compiler validates and consumes the resulting
plans. [UEFI ownership](../build/uefi_entry.md#authored-firmware-definitions-and-adapters)
introduces neither a compiler-owned table schema nor a separate layout mechanism.

<a id="home-layout-realization"></a>
## Layout contracts and optimization

Every storage layout in Omega is a `Layout<Value>` policy. There is no separate
"fixed layout" tier versus a magic compiler-only layout tier: `OmegaLayout<Value>`
is simply the default `Layout<Value>` policy when no layout is named explicitly.

A `Layout<Value>` policy defines the **observable** geometry contract. Whenever a
value crosses an ABI or hardware boundary, serializes, exposes raw bytes or
addresses, participates in a same-storage recast, or answers a layout query
(`size_of`, `align_of`), it must observe the validated plan produced by its
selected `Layout<Value>` (`OmegaLayout`, `CLayout`, `PackedLayout`, or a custom
policy).

When a value's layout is **not** observed, the compiler may choose any physical
representation that preserves language semantics and applicable representation
commitments—holding fields in registers, reordering, packing, eliminating tags,
or eliminating dead storage—regardless of which `Layout<Value>` policy the type
uses (including `CLayout`). No source annotation or separate layout policy is
needed to enable these optimizations; optional optimizations follow the ordinary
[selection and validation rules](../build/optimizations.md).

All readers, writers, projections, and layout queries must agree on the chosen
realization. Once a layout-dependent observation or checked contract fixes a
relationship, later transformations must preserve it. Explicit placements, ABI
contracts, exposed bytes and addresses, compatible views, loans, custody,
cleanup, and permitted survivor/recovery behavior all constrain the choice even
when storage never crosses an ABI.

For example, a sum with a payload-free first case and a nonzero integer payload
in its second case may encode the first case as zero and the second as the
payload itself. The realization must prove that these encodings distinguish
every admitted observation and preserve zero's first-case meaning. This example
grants no fixed byte-size guarantee and no general rule that a gated payload
has a niche; failing to prove zero validity does not prove an unused
representation pattern.

[Invariant windows](../language/dependent_values.md#invariant-windows) keep
their existing source rules. A payload predicate may be temporarily broken
during repair, so a compact realization must preserve legal case observations,
repair paths, cleanup, and surviving storage—keeping case information where
needed or picking another representation. An optimization cannot demand an
extra window fence or per-write predicate check just to fit its encoding.

A [same-storage recast](recasts.md#layout-optimization-and-recasts) constrains
both representations and every permitted aliasing observation. The compiler may
optimize both layouts jointly when the cast remains valid; equal resulting
sizes alone are not enough. When a transformation cannot preserve an admitted
use, it must keep a compatible realization rather than reject that use because
of an optional optimization. The compiler still rejects invalid layout or
recast requests.

The concrete representation and its selection dependencies enter the validated
plan and artifact identities consumed by layout queries, recasts, and ABI
planning. The language defines these preservation rules; eligibility
algorithms, proof procedures, and profitability heuristics belong to the
implementation and its versioned optimization policy.

## Policy evaluation and schema

A layout policy is a named implementation of the core trait `Layout<Value>`,
not a data type or boundary service:

```omega
public trait Layout<Value> {
  machine plan(
    schema: Schema,
    target: LayoutTarget
  ) -> LayoutPlan
  reaches none
  terminates;
}
```

The empty reach ceiling and termination guarantee cover the entire selected
execution closure. Ordinary checked helpers are allowed; hidden host calls,
native borrow operations, and imported effects are not. `LayoutTarget` provides
immutable target facts—scalar geometry, alignment, endianness, and applicable
ABI facts—without exposing host services, private source structure, or compiler
storage.

`LayoutPlan` is the core plan type in `{omega}/language/core/memory/layout.omg`. It is
ordinary data, not a proof evidence record of validity. The compiler validates every
returned plan before storage, projection, recast, or ABI consumers use it. A
package-defined implementation has the same rights and obligations as one
shipped in core or system.

For example, a sparse Darwin view may select:

```omega
public DarwinStatLayout satisfies Layout<DarwinStatRecord> {
  machine plan(
    schema: Schema,
    target: LayoutTarget
  ) -> LayoutPlan {
    darwin_stat_plan(schema, target)
  }
}
```

Here `darwin_stat_plan` is an ordinary package helper returning the authored
placements. There is no empty policy data declaration, data-owned machine,
implicit receiver, or attached-`plan` naming convention. Selection follows
[named implementation rules](../language/conformances.md#declaration-and-selection).

This target-resolved `|layout|::Schema` is distinct from the target-neutral
[`|reflect|::TypeSchema`](../language/reflection.md#schema-and-layout). Their
checked join preserves exact owner, application, member, relevance, and schema
revision. Semantic graph indices are neither physical field keys nor byte
offsets. Reflection descriptions do not inherit fixed layout-carrier capacities;
they remain complete or report resource/production failure.
Layout consumers still follow the validated plan and its supported placement
constraints.

Reflection retains fields, sum cases, structured-case payload fields, and
retired identities per scope. Ordinary fields and cases may carry stable `#ID`
identities, and `retired #ID;` reserves removed identities. Numbering is
all-or-nothing within each record, sum, or structured payload scope. Authored
case order stays available to layout policies. Canonical numbered schemas
and plans sort members by stable identity; those identities are not runtime
discriminants.

Stable identities are nonnegative `u64` values, unique within their scope and
disjoint from its retired identities. A retirement declaration also turns on
numbered mode. Renaming a member preserves its identity; numbering itself
determines neither source matching order nor physical placement. An erased
numbered field keeps its semantic and historical schema identity (including
compatibility and retirement history) without codec placement, tag, or bytes.
Decoding establishes its erased term by checked elaboration; erasure never
renumbers other members.

Opaque member keys, stable identities, sizes, alignment, offsets, bit widths
and indices, tags, and counts use `u64`, not `address`. An absent stable
identity is `Optional<u64>`, not an integer sentinel. Evaluation preserves all
64 bits; host-size conversion is checked only at the consuming allocation or
slice boundary. Compact schema/layout fingerprints are report coordinates, not
authority: consumers keep and replay the exact schema and validated plan.

## Size and alignment queries

The compiler-known core queries `size_of::<Value>()` and `align_of::<Value>()` return
`u64` byte counts for the selected target and validated layout of `Value`. They are
core names, not keywords, casts, or permission to replace the layout policy.

```omega
const descriptor_bytes: u64 = size_of::<CLayout<Descriptor>>();
const descriptor_alignment: u64 = align_of::<CLayout<Descriptor>>();
```

`size_of` requires a fixed complete extent and includes the plan's padding. It
measures only that carrier's own storage, not recursively owned allocations or
the pointee of a reference. `align_of` requires a known validated alignment and
may be available even when a value's encoded length is dynamic. A dynamic wire
layout needs an ordinary value-specific sizing machine for its byte length, not
a fabricated fixed `size_of`. Erased fields add no physical storage; a valid
zero-sized layout may report zero, whereas a proof-only carrier with no runtime
layout gets no fabricated size or alignment.

The [unsized Boolean](../language/numeric_values.md#boolean-conversions-and-storage)
has no default storage geometry. Both queries reject `bool`. Require an
explicit Boolean width for storage, raw views and foreign ABI classification.
An internal calling convention or temporary register choice cannot supply
that width.

An explicit representation application names the geometry being measured. A
bare `size_of::<Value>()` or `align_of::<Value>()` uses the default-storage rule for
that occurrence and does not attach a layout to the declaration of `Value`. Queries
use the exact same schema, target, and layout-policy application as placement
and ABI, running under ordinary semantic-evaluation admission once those inputs
exist. Interpretation reports the selected target's layout, never the host
interpreter object's allocation size. Unresolved or circular layout
dependencies reject. A query exposes geometry only: it reveals no private
fields and establishes no backing, resident validity, access rights, or recast
compatibility.

These queries accept data types. Executable machine entries and their late code
regions instead use [address and code-layout queries](../language/counts_and_addresses.md#native-code-layout-queries).
Neither `usize` nor a dedicated alignment carrier is introduced.

The separate value form `align_of(value)` observes a live storage location,
following a reference to its referent and a nonempty slice to its first
element. It may prove stronger alignment than a type's layout minimum without
measuring a reference descriptor or creating access authority. Its runtime and
interpretation rules are in [location alignment](../language/counts_and_addresses.md#location-alignment).

## Placement vocabulary

The compiler owns a closed placement vocabulary, and policies compose its
primitives. A new format normally needs only a library policy; a new primitive
needs compiler support. Entries use compiler-issued schema-field keys rather
than array positions, and fragmentation or overlays may emit multiple entries
for one field. Each `FieldEntry` pairs its schema `key` with
`representation: FieldPlan`, which covers encoding and fragmentation as well as
byte position.

A fixed layout
places the fields of the exact type application selected by the caller. Its
policy computes offsets, alignment, and total extent including tail padding—for
instance, 13 bytes padded to an eight-byte multiple produces a fixed size of 16,
with required starting alignment specified separately. The generic C policy
selected by `CLayout<Value>` computes these from the schema and target ABI. A
format may also specify a placed field's byte order.

Changing an integer carrier width selects a different type, so declare the
stored width on the field—or parameterize only the fields that vary:

```omega
public data Header<const ENABLED_BITS: u64>
requires ENABLED_BITS == 1 || ENABLED_BITS == 8
{
    enabled: u<ENABLED_BITS>;
    parity: u1;
}

public machine to_device(header: Header<1>) -> Header<8> {
    mutable device: Header<8>;
    device.enabled = header.enabled as u8;
    device.parity = header.parity;
    device
}
```

The device policy places `Header<8>`. The return conversion must prove
`enabled` fits in one bit, report failure, or apply the device protocol's
explicit decoding rule. A policy cannot swap generic arguments or alter a
field's integer width or signedness: a record storing
a signed byte declares an `i8` field, and a caller wanting `i64` runs an
ordinary checked conversion. Wire formats encode and decode under their
[codec contracts](codecs.md).

| Placement | Meaning |
| --- | --- |
| `At(offset)` | Whole-field placement at a byte offset. |
| `Bits(container, container_width, destination_lsb, source_lsb, width)` | Place a specified source-bit fragment in a transfer container. |
| `Varint(tag)` | Variable-length wire placement under a schema tag. |
| `LengthPrefixed(tag)` | Length-prefixed wire placement under a schema tag. |

In an explicit fixed layout, `Bits` fragments must cover every source bit of
the declared field exactly once. A `bool<WIDTH>`, `i<WIDTH>` or `u<WIDTH>`
contributes `WIDTH` bits. Only `bool1` fits a single Boolean bit slot; the two
truth values do not shrink `bool8` to one bit. A `u8` field constrained to at most 7 still has
eight source bits: a three-bit placement rejects for that field and fits a `u3`
field instead.

When layout is unobserved ([layout contracts and optimization](#layout-contracts-and-optimization)), the compiler may
store a private copy of that constrained value in three bits, hold it in a
register, or eliminate it whenever every defined observation stays the same. An
ABI, explicit placement, or admitted byte view must still observe the promised
representation. Storage assumptions outside the language and applicable
contracts impose no extra preservation rule.

### Tagged and untagged overlays

A fixed tagged-sum plan sets the tag's placement and integer representation,
mapping each represented case key to a distinct representable tag value and a
group of placements keyed by that case's payload fields. Policies may walk the
schema or use [named case and payload selectors](../language/reflection.md#typed-declaration-selectors).
The compiler checks case coverage and ownership, tag and payload bounds, and
overlap among placements that are live together (including the tag). Mutually
exclusive cases may share payload bytes.

For example, a two-byte device reading puts a `u8` tag at byte zero: tag 7
selects an `i8` temperature at byte one, and tag 42 selects a `u8` error code
at byte one. Bytes `07 FF` mean −1, and `2A FF` mean error 255. An unknown tag
fails checked construction or decoding. Projecting a payload requires knowing
the active case for that exact storage, and any write that may change the tag
must keep or re-establish that evidence before further typed access.

An untagged overlay explicitly groups field placements that may alias. Writing
one view updates the shared storage seen through the others, so each typed
access must prove initialization, validity, authority, and loan compatibility
for its actual region. Two integer views of initialized bits can both be read.
A protocol that also tracks which member was last written can use an ordinary
domain with checked issuance and mutation rules; overlap itself grants no such
evidence. Converting to an overlay must prove the requested field values can
coexist in its bytes. Ordinary record placements still reject unintended
overlap.

### Runtime-indexed access

A view over existing storage may compute placement from runtime inputs in an
ordinary checked machine. Every projection must stay within the authorized
backing and meet the requested operation's representation requirements.
Exclusive loans must account for their actual backing regions throughout their
lifetimes, with disjointness proved statically or by a checked runtime guard.
Read-only views may revisit a region. A view promising independent mutable
access for distinct indices must prove that promise over its admitted indices.
Two sequential writes through the same exclusive backing need only the loans
active at each write.

For example, row stride 2 and column stride 4 (in element slots) both map
(2, 0) and (0, 1) to slot 4. Reading both succeeds, while simultaneous
exclusive borrows of those two elements reject. This rule holds for any checked
mapping without a compiler-recognized stride formula or custom indexing
operator. [Core memory](../resources/memory.md#placement-views-and-bulk-transitions)
and [indexed custody](../resources/indexed_custody.md) repeat an established
cell footprint for a runtime count without needing a runtime-sized inline array
type, using the same native stride as a native array of the cell type.

## Validation and identity

A validated plan proves that:

- every referenced field belongs to the schema and meets required coverage;
- sizes, offsets, strides, alignments, and bit containers are valid and bounded;
- non-overlay destinations do not overlap;
- fragments tile source bits exactly, with no unpermitted source or destination
  gaps or overlap;
- overlay and tag rules agree, and dynamic extents fit their enclosing carrier;
- every private materialization demand gets one compatible supply, with no
  duplicate, overlapping, or unresolved demand; and
- normalization yields a single stable identity.

The normalizer owns published layout/type identity. Proofs may enable a
permitted representation optimization, whose concrete plan and selection
dependencies keep their own identities, but proofs cannot equate incompatible
plans or alter a committed ABI. A plan application's canonical identity is
independent of how its validity was proved. Consumer applicability is derived:
setting a flag cannot make a symbolic relocation decodable or a variable-length
wire field safe for MMIO.

Native-only [private callback demands](../build/private_callbacks.md) are typed
materialization slots, not semantic fields or author-writable holes. Their
compiler-known slot sources distinguish semantic fields, constants, private
materializations, and padding. The consuming plan must discharge them, and
ordinary source projection or serialization cannot expose their contents.

## Derived consumers

[Width-indexed Booleans](../language/numeric_values.md#width-indexed-booleans)
and [integers](../language/numeric_values.md#width-indexed-integers)
separate semantic width from storage geometry. Home storage for `u13` need not
be a packed 13-bit field, and arrays use their selected element stride rather
than implicit bit packing. Multiword values have fixed storage and acquire no
hidden heap backing. Padding carries no universal zero- or sign-extension
promise and cannot affect arithmetic or value-based hashing. Byte serialization
and observation use explicit representation contracts. A packed field that
cannot support an ordinary loan uses its accessor or codec path instead of
inventing an aligned reference. Recasts still prove validity, access, and
handback, not just equal stored sizes.

One normalized geometry can serve owned-buffer codecs, direct plan-laid field
projection, checked shared/mutable byte-region views, placed access over an
authorized extent, ordinary value materialization, and symbolic data/entry
materialization. Each consumer checks its own applicability without reauthoring
geometry. Validation and materialization reject incomplete or invalid values
before mutating the destination.

By-value ABI classification uses the stored field type and its validated
placement and alignment. Named scalar materialization checks signed or unsigned
fit before modifying destination bytes. An unresolved narrowed symbolic value
rejects unless an admitted post-handoff writer keeps the exact fit constraint
and checks the resolved value before writing or publishing its context;
resolution never licenses truncation.

Erased bindings are required semantic terms and part of type identity, but have
no physical field key, access decision, or initialization bytes. A complete
erased-only value can therefore materialize zeroed plan storage without
inventing a runtime field or dropping semantic custody.

An [access plan](../resources/access.md) attaches to a domain and names
semantic regions via reflection, including whole-object and field rules. It
holds no `LayoutPlan`, and a layout plan holds no access policy. An
`AccessPolicy` consumes the semantic `|reflect|::TypeSchema`, whereas layout
policies consume the target-resolved schema. Establishment joins their
independently checked results by exact semantic-member correspondence and then
checks actual supply. One field may map to several layout fragments without
duplicating its authorization rule. A separate provider receipt gives a
resource profile standing as supply. Neither layout compatibility nor an
unrestricted caller list grants backing authority, resident custody, or device
correspondence.

## Representation applications

`LayoutStorage<Value, Policy>` is the compiler-supported core constructor for
representation storage. `Value` is the complete semantic type application, and `Policy`
is an explicitly selected named implementation satisfying `Layout<Value>`—not
a data subject or inferred visible conformance. Its normalized application
preserves both selections, validated geometry, target dependencies, ownership,
qualifications, and lifetime obligations. It adds no wrapper header or
separately stored `Value`; field projection accesses `Value`'s authorized members directly
through the chosen geometry rather than through a `value: Value` wrapper.

Library families use [transparent generic aliases](../language/generics.md#transparent-type-aliases):

```omega
public data OmegaLayout<Value> = LayoutStorage<Value, OmegaPolicy<Value>>;
public data CLayout<Value> = LayoutStorage<Value, CAbiPolicy<Value>>;
public data PackedLayout<Value> = LayoutStorage<Value, PackedPolicy<Value>>;

data Descriptor {
  kind: u32;
  address: u64;
}

machine consume(descriptor: @CLayout<Descriptor>) {
  inspect_descriptor(descriptor);
}
```

`OmegaPolicy<Value>`, `CAbiPolicy<Value>`, and `PackedPolicy<Value>` are ordinary generic named
implementations; their package names and bodies are not compiler syntax. Core
or system may supply default Omega and C layouts, and community packages may add other policies
using the compiler's existing placement vocabulary. Nested representation
choices are explicit parts of policy composition so an outer policy never
accidentally inherits an unrelated native child layout.

Data declarations stay layout-neutral, and domain qualification does not select
a storage layout. An unqualified storage declaration or parameter uses
`OmegaLayout<Value>` as its default layout policy for that occurrence, not a layout ambiently
attached to `Value`. Distinct representations never implicitly coerce, repack, copy
linear content, or swap references. Recasts keep their compatibility and
custody rules, and conversions use explicit
[representation conversions](codecs.md#representation-conversions).

For a complete C record, the reusable C policy computes placement from its
declared members and the target ABI. A sparse foreign view needs a custom
policy—for example, Darwin's timestamp includes both seconds and nanoseconds,
so a record listing only seconds cannot infer the omitted members or full
native extent. Layout validation proves internal geometry, not agreement with a
foreign header or external behavior.

Packed layout is a policy, not a `[packed]` escape hatch. Bit-addressable
fields use ordinary integer carriers with range contracts rather than extra
integer primitives. `OmegaLayout`, `CLayout`, `PackedLayout`, and custom
policies all share one `Layout<Value>` mechanism. Variable-length wire formats do not gain fixed
offsets, addressable fields, or by-value C ABI eligibility.

## Compile-time journey and Build

The representation application selects the exact policy implementation. The
compiler supplies its authorized schema and target facts, checks compile-time
admission, evaluates the policy, validates the returned plan, and produces the
representation application consumed by storage, projections, and ABI planning.
Neither reflection nor a plan record supplies its own validation authority.
Equivalent applications share canonical identities under the normalizer; a
fabricated name, digest, or helper call is not a plan receipt. Cyclic
representation dependencies reject.

A package's `build.omg` declares ordinary dependencies and target/configuration
inputs, while foreign calls keep their own provider and binding selection.
There is no per-layout registration, Build blessing, manual invocation of
`plan`, or layout-specific host grant. Importing a package does not instantiate
its layouts. Ordinary package review and compile-time execution admission still
apply.

## Layout demand and validation

Concrete target-layout
evaluation is demand-driven. The compiler does not pre-evaluate every
fixed-representation application in imported library bodies just because those
bodies are resolved, typed, or checked. A use reached by no entry, no selected
Build-row closure, and no other checked consumer stays a deferred layout
application, not an accepted concrete target plan.

An entry or target-keyed Build row demands the layout applications used by its
full closure, including helpers, callbacks, and selected implementations. Each
row keeps its own target applicability even when that target is outside the
requested output set: `--target` does not skip validating another declared
row's demanded layouts. Target keys stay on Build rows; source bodies do not
gain target tags from this rule.

Storage, projections, ABI planning, and compile-time operations that need
concrete geometry must establish their exact layout demand first. For example,
evaluating `size_of::<Value>()` or a proof needing a concrete field offset cannot
use a placeholder or unvalidated plan. Every demanded policy still goes through
admission, evaluation, and full validation with the exact schema,
representation application, and target facts. Layout-dependent constants keep
their multi-target agreement rules.

Every supplied implementation still undergoes ordinary source checks, including
invalid code in unselected bodies, without requiring speculative target-fact
layout formation for unused applications. Any later selection or consumer must
validate a newly demanded application before establishing an operation's
obligations, publishing a realization, or executing. Missing facts, invalid
plans, cycles, and incompatible target geometry reject at that point—never
producing fabricated zero sizes or deferred success receipts.

As a result, a package can contain a latent target-layout incompatibility that
surfaces only when a consumer demands that application. This is an accepted
diagnostic-timing trade-off, not evidence that the unused layout was validated.
Deferral changes only when work runs, never the validity, authority, or custody
a consumer requires.

Applying a layout to existing storage cannot enlarge its authorized footprint
or widen its access mode, exclusive loan, lifetime, or content custody. New
storage follows ordinary allocation and storage-admission rules; a plan grants
none of that authority. Owning mutable bytes allows writing them under existing
rules without adding a new authority system. Encoding address bits or
reconstructing an inert pointer grants no access authority. Typed observations
must establish their values and qualifications, and byte writes follow existing
invariant-window and restoration rules. The foreign API, representation,
calling plan, and admitted external contract remain explicit audit points; no
geometry check proves an external implementation honest or grants authority
over addresses stored as bits.
