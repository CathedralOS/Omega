# Representation-compatible recasts

A recast borrows existing storage under a different type when normalized layout
and semantic facts prove representation compatibility:

```omega
let raw: @GdtRaw = @gdt as @GdtRaw;
let writable: @mutable u32 = @mutable float_bits as @mutable u32;
```

A recast preserves backing address, access authority, provenance, and lifetime.
It is neither an unchecked transmute nor an executable conversion; value
conversions and fallible foreign validation are ordinary contracted machines.

For a copyable scalar, reading through a checked shared view produces an
independent value:

```omega
let bits: u32 = 0x3F80_0000u32;
let view: @f32 = @bits as @f32;
let value: f32 = $view;
```

The [core float bit wrappers](../language/numeric_values.md#floating-representation-and-classification)
are ordinary library helpers built on this mechanism, not compiler-known
`to_bits`/`from_bits` operations. They preserve the presented bits without
numeric conversion or silent NaN quieting. A value-level `bits as f32` is not an
owned bit cast, and owned aggregate reinterpretation would need its own move,
ownership, cleanup, and validity rules; this page adds none. Computed NaN
observations keep their exact-bit rules.

The compiler-known [address queries](../language/counts_and_addresses.md#address-exposure)
`address_of(reference)` and `address_of::<SelectedMachine<Arguments>>()` are not
recasts. They expose a storage or executable-entry address without creating a
new view, calling contract, or inverse conversion from `address`.

<a id="fixed-extent-view-of-a-slice"></a>

## Slices and fixed-array references

For a borrowed fixed array `block: @[Element; COUNT]`, `block as @[Element]` views all `COUNT`
elements of the same backing. To pass it where a slice is expected, write
`consume(block as @[Element])` with the element type in scope; a bare `consume(block)`
fails the parameter check.

Casting `window: @[Element]` to `@[Element; COUNT]` requires proof that the entire window has
exactly `COUNT` elements. Select a prefix explicitly when the source can be longer:

```omega
let block: @[u8; 16] = @row[0..16] as @[u8; 16];
|u8x16|::load(block)
```

The slice range requires at least sixteen elements and proves length sixteen.
Both directions preserve storage, lifetime, and access. A mutable result
requires exclusive mutable access to the selected elements, and writes update
the original backing.

## Layout optimization and recasts

A same-storage recast constrains [home-layout realization](plans.md#home-layout-realization).
The compiler may optimize both representations together when every permitted
read, write, and alias keeps its meaning. Shrinking two layouts from sixteen
bytes to twelve does not make them compatible: field placement, encoding,
alignment, validity, authority, and custody must still satisfy the recast check.
Exposed bytes and addresses keep their observation contracts.

An admitted recast may restrict an optimization or require keeping a compatible
layout; an optional optimization cannot invalidate an admitted recast. The
compiler still rejects a recast whose selected representations are incompatible.
A [representation conversion](codecs.md#representation-conversions) may
rearrange values into new storage, whereas a recast stays on the same backing
and cannot silently turn into a conversion.

## Shared and mutable views

Given compatible geometry, let `Source` and `Target` be the source and target sets of
valid representations. A shared view requires `Source` to imply `Target`. An immediately
established mutable view requires both `Source` to imply `Target` and `Target` to imply `Source`, so
every value writable through the target leaves the source valid when the loan
ends. Equal byte counts alone prove neither direction.

The source includes [the lender's declared local or field domains](../language/dependent_values.md#lent-storage-retains-its-declared-domains),
not just its unqualified carrier. Dropping a domain from the borrowed type does
not erase those handback obligations. A helper taking the weaker view needs a
checked contract that lets its caller discharge them; entry-only predicate
expiration does not allow returning invalid source storage.

Raw bytes do not establish typed predicates or stronger foreign validity.
Mutable raw-byte views require existing total-write or checked fit evidence.
Established typed views may keep or weaken facts under this rule. A recast
cannot replace runtime conversion, validation, or authorized semantic
establishment. An exclusive cast may instead open deferred establishment as
defined below; the cast itself provides no missing evidence.

Unsized views compute length by exact tiling of the source region. Neither a
zero-sized element nor a nonzero remainder can determine length. A runtime byte
offset needs proved alignment congruence before supporting multi-byte elements;
bounds alone prove neither alignment nor tiling.

For [classified elements](../language/secret_data.md#expressions-and-storage),
equal representation cannot authorize removing secrecy. A shared view can
add protection. A mutable public loan cannot become a mutable secret loan
because handback would expose newly written secret values as public.

## Deferred establishment on exclusive storage casts

An exclusive storage recast may open an
establishment window when target validity remains unproved. It uses ordinary
`as` and the invariant-window proof-debt rules—no unchecked cast, new
keyword, runtime poison flag, or new domain-minting route. The initial result is
an exclusively held, target-shaped place awaiting establishment, not a valid `Target`
value.

Geometry, bounds, alignment, lifetime, access authority, and exclusive custody
of the entire target footprint (including padding) must already hold; only
target validity is deferred. Slicing still requires exact tiling. An address or
equal byte count does not establish backing. `boundary data` supplies a layout
contract, not content validity, grant authority, or a foreign protocol.

The checker records the exact storage version, remaining target validity and
qualification obligations, occupied source content, and source handback
obligations. The pending view excludes competing source-byte and typed aliases,
and overlapping writes invalidate prior facts. Any retained shared reader or
external writer blocks opening the window unless exclusion is proved.

Writes initialize fields with valid values under existing access rules. No read
may treat an unestablished enum tag, reference, field, or domain as valid, and
code cannot materialize invalid reference bytes and check them afterward.
Reading an independently established field requires its own validity and access
facts and cannot assume the unfinished whole's invariants. Raw-byte validation
must use a legal byte read under exclusive custody, not a concurrent alias.
Write-only access cannot read its referent. Authorized domain-establishment
routes and reader/writer restrictions apply throughout.

Completing target establishment closes the window and allows ordinary typed use.
Forming the pending view does not immediately demand a valid `Target`, and later uses
follow the existing [consumption fences](../language/dependent_values.md#invariant-windows).
While unfinished, the view cannot escape as a valid reference, cross an ordinary
valid-`Target` call, or be published to another process or device. There is no
whole-value mid-window helper-call or terminal-transfer exception.

Ending the loan must satisfy the original source's validity, ownership, and
cleanup obligations. A narrower target (`Target` implies `Source`) discharges the
representation check once established, but not source custody or resource
conservation. Otherwise, source restoration needs independent proof; opening a
window does not license arbitrary reversible reinterpretation. An occupied
affine or linear value cannot be overwritten or forgotten with cleanup or
ownership debts unpaid.

Abandoning a failed initial establishment produces no whole `Target` and runs no
whole-`Target` destructor. It returns the backing under its existing claim only after
accounting for any independently initialized resource-bearing fields and
restoring the original source obligations. There is no implicit byte rollback or
resource-leak exemption. This differs from discarding an already-established
value whose invariant was broken.

Shared casts stay strict, and access-view recasts remain forbidden. Deferred
establishment neither bypasses access establishment nor adds atomic or
concurrent access. Ordinary initialization and explicit access initialization
remain valid alternatives.

## Access authority and concurrent observation

Representation compatibility is
necessary, not sufficient. Every storage operation enabled by the target view
must be authorized by the source access and its established evidence. A recast
cannot add read, write, or concurrent-mutation permission, bypass required
atomic observations, or evade ownership, custody, domain, or synchronization
obligations. Judge the enabled operations, not just whether the reference is
spelled `@` or `@mutable`.

[Domain-owned access restrictions](../language/domains.md#domain-owned-read-and-write-authority)
are part of source authority. Forgetting a domain with an access policy preserves
that restriction on the resulting view; the compiler rejects any target or use
needing broader authority. Neither exclusive ownership nor an atomic-to-atomic
or intermediate byte cast bypasses a domain policy. Erasing non-owning meaning
remains legal when it does not widen access.

Because [atomic operations](../language/concurrency.md#atomic-operations) can
write through shared access, their access rules govern recasts too:

| View change | Required access judgment |
| --- | --- |
| Ordinary shared storage to shared atomic storage | Reject when the target introduces concurrent-write authority absent from the source. Equal bits do not grant it. |
| Shared atomic storage to ordinary shared storage | Reject when ordinary observations would bypass the required atomic protocol. Non-atomic observation requires established exclusion over the backing, not just ownership of a view descriptor. |
| Exclusive ordinary/atomic storage to another exclusive representation | Requires actual backing exclusivity and unchanged operation authority. Immediate established views prove two-way validity; deferred establishment follows the window and handback rules above. Atomic storage is not categorically excluded. |
| Atomic storage to another atomic view | Preserve the authorized operations, observation protocol, and validity obligations; the cast is not rejected just because both views are atomic. |

A shared target that permits mutation must also preserve source validity across
its authorized writes; the shared-view implication alone does not discharge that
check. Reborrowing or casting through intermediate byte views cannot evade these
rules.

Recasts introduce neither nominal data-alias syntax nor a special
representation-access permit, and do not establish a mutex protocol: holding
atomic access does not by itself prove exclusive custody of a separate payload,
and domain minting alone does not restrict every operation on an existing value.

## Access views

Domain qualification does not exempt a view from these checks. Ordinary Stable
recasts keep the domain's restrictions on the same storage. A cast cannot
re-plan operation-governed External or Atomic backing, reveal a denied field, or
manufacture a stable or exclusive loan from an accessor. A new interpretation
requires explicit [access establishment](../resources/access.md) through
underlying authority, with independent layout, observation, and custody checks.
Detached snapshots may be recast under their own contracts without erasing
restrictions still governing the source storage.
