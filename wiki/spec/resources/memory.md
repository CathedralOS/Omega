# Core memory authority, residency, and mappings

An address is plain data, not authority. Computing, copying, or comparing an
`address` gives no right to read or write storage, install a mapping, run code,
or transfer control. Memory operations require checked authority, complete
compiler-understood operation contracts, or admitted provider commitments with
receipts. Wrappers preserve reach, authority, clobbers, trust, and
installed-root obligations.

An [access-qualified view](access.md) interprets existing authority, retaining
exact backing, policy, independent layout, loan or owned claim, and provider
evidence. A boundary may supply an established view or qualified backing to
establish one. An access plan states demand, not supply; matching numeric
geometry or building a plan never mints `Backed` or device correspondence.

Allocators, arenas, growable collections, and storage wrappers are ordinary
checked library code outside `omega::core` and outside the compiler. Replacing
or deleting any allocation library requires no change to the language
specification or compiler.

## Backing geometry and authority

`omega::core` separates inert geometry from protected memory authority. A bare
linear carrier
`Region<AddressSpace, Access, Fill, base: address, length: u64>`
(`[linear, erased]`) carries **zero authority** by itself—constructing or
matching numeric `(base, length)` with any `AddressSpace`, `Access`, or `Fill`
arguments grants no access or ownership. Placing `AddressSpace`, `Access`, and
`Fill` as ordinary type indices lets generic checked operations (such as
`split_vacant` and `merge_vacant`) preserve address spaces, access rights, and
zeroing facts through ordinary Omega generics with zero compiler
special-casing.

Authority is expressed solely through protected domains on
`Region<AddressSpace, Access, Fill, base, length>` (each sealed with
`Issuance::Only` per [authority rules](authority.md#establishment-routes)) and
`Resident`, all occupying zero runtime bytes while executable addresses and
lengths live in ordinary runtime arguments or fields under
[runtime index identity](../language/generics.md#runtime-index-identity-and-storage):

| Concept | Form | Meaning |
| --- | --- | --- |
| `AddressSpace` | Ordinary type index | Identifies the memory coordinate space (`PhysicalRam`, `ProcessA::Virtual`, `ActiveVirtual`, an I/O-port space, etc.). |
| `Access` | `Unmapped`, `ReadOnly`, or `ReadWrite` | Separates CPU addressability and access rights: `Unmapped` is non-addressable storage (such as unmapped physical RAM), `ReadOnly` is mapped CPU-addressable read-only Stable RAM (such as loaded image sections or RO mappings), and `ReadWrite` is mapped CPU-addressable read/write Stable RAM. |
| `Fill` | `UnknownFill` or `ZeroFilled` | Tracks live storage contents independently of occupancy (`Vacant` vs. `Resident`): `ZeroFilled` proves every byte in the region is currently zero (preserved across `split_vacant` and `merge_vacant`, and **invalidated to `UnknownFill` by any potentially nonzero write**); `UnknownFill` makes no claim about byte values (including previously written bytes or loaded image contents). |
| `Backed` | `Region<AddressSpace, Access, Fill, base, length> in Backed` | **Canonical protected backing authority** (`requires no_wrap(base, length)`, owner-unique `Measure<IntervalSet<AddressSpace>>`). Proves exclusive custody of an actual storage range in `AddressSpace` with the stated `Access` and `Fill` properties. |
| `Vacant` | `Region<AddressSpace, Access, Fill, base, length> in Vacant` | Protected domain proving no established live value occupies this region (independent of `Fill`, allocation strategy, or readability; never inferred from the absence of active views; mutually exclusive with `Resident`). |
| `Resident` | `Resident<AddressSpace, Access, Value, addr>` | Erased linear proof that one complete established `Value` occupies aligned, addressable (`Access == ReadOnly || Access == ReadWrite`) ordinary-RAM address `addr` in `AddressSpace`, retaining `Backed`, exact `AddressSpace`, and exact `Access` for `[addr, addr + stride(Value))` plus all of `Value`'s linear, loan, non-runtime, and footprint obligations. Explicit non-default and device policies use `Resident<Placement, Value>` ([access policies](access.md#establishment-and-retirement)). |

The transparent geometry obligation is
`embed(base) + embed(length) <= address::Bound`, evaluated in unbounded proof
`Int` against the sealed target bound. It is neither wrapping arithmetic nor an
executable Boolean check, and proving it never establishes `Backed` or any
`Access` or `Fill` authority. See
[counts and addresses](../language/counts_and_addresses.md).

`Access` is a closed copyable sum. The mode is a compile-time argument, as
in `Region<Space, Access::ReadOnly, Fill, base, length>`. The short case
names below refer to that same declaration. A named constant evaluating
to the same case identifies the same specialization. A case from another
declaration, an integer and a user-defined marker cannot stand in for it.
Selecting a case grants no backing, occupancy or mapping authority.

Because `Backed` projects into `IntervalSet<AddressSpace>`, identical numeric
addresses in distinct spaces—such as Process A virtual `0x1000`, Process B
virtual `0x1000`, and `PhysicalRam` `0x1000`—live in distinct coordinate spaces
and can never be mixed or conflated by `separate` or `remainder`
([independent and related measures](measure.md#independent-and-related-measures)).
Because `Resident<AddressSpace, Access, Value, addr>` retains both
`AddressSpace` and `Access`, extraction always recovers the exact original
address space and original access rights—equal numeric addresses never conflate
spaces, and read-only storage can never escalate to writable storage. Owning
physical RAM (`Region<PhysicalRam, Unmapped, UnknownFill, 0x1000, 4096> in
Backed & Vacant`) never authorizes reading or writing virtual address `0x1000`
without an established mapping granting `ReadOnly` or `ReadWrite`. Bare
`Backed` implies no undeclared reclamation or hardware relationship; dynamic
lookup, release, or revocation uses a provider-owned linear reclamation ticket.

### Trust boundaries and acquisition

External `Region<AddressSpace, Access, Fill, base, length> in Backed` authority
is established **only at the `Build`-admitted operation that actually acquires
or receives the memory**—never by a closed list of OS, bootloader, or device
traits in `omega::core`, and never by a standalone integer-to-authority
`establish(base, length)` helper callable on arbitrary caller-supplied
addresses ([initial-call authority](authority.md#initial-call-authority)):

- **`build.omg` selects and admits the trust boundary:** `Build::bind` binds
  installed entry roots ([entry roots](../build/entry_roots.md)) and
  `Build::select_provider` selects external acquisition providers (using
  explicit role parameters where multiple suppliers coexist).
- **The acquisition or entry boundary establishes `Backed` once:**
  - A hosted OS virtual-memory call (`VirtualAlloc`/`mmap`) returns an owned
    mapping carrier containing `[erased] Region<ActiveVirtual, ReadWrite,
    ZeroFilled, base, length> in Backed & Vacant` alongside its linear
    reclamation ticket.
  - An installed boot or firmware entry contract hands initial unmapped
    physical RAM as `Region<PhysicalRam, Unmapped, UnknownFill, base, length>
    in Backed & Vacant` (and already-loaded read-only image sections as
    non-vacant `Region<ActiveVirtual, ReadOnly, UnknownFill, base, length> in
    Backed`).
  - Admitting a supplier never makes an arbitrary integer address valid or
    permits conflicting claims over overlapping physical memory. A
    fingerprinted postcondition bounds each call's geometry in the same
    canonical interval algebra as `Measure`, and a result-selected base proves
    size, never freshness.
- **Everything below that boundary is untrusted checked Omega:** Once initial
  `Region<AddressSpace, Access, Fill, base, length> in Backed` enters checked
  code, physical frame allocators, buddy allocators, slab allocators, bump
  arenas, and growable collections subdivide and recompose that `Backed` region
  purely through `Measure<IntervalSet<AddressSpace>>` and
  [`Each`](indexed_custody.md), requiring no extra provider admission.
  Establishing CPU page tables or hardware mappings to turn `Unmapped` physical
  backing into `ReadOnly` or `ReadWrite` virtual memory remains gated by
  explicit hardware authority under
  [mapping and reclamation](#mapping-and-reclamation).
- **Scoped stack backing:** For freestanding, Wasm, or test code needing no
  external supplier, `omega::core` permits a safe scoped
  `Region<ActiveVirtual, ReadWrite, UnknownFill, base, length> in Backed &
  Vacant` borrow over a caller-owned `@mutable [u8; N]` stack buffer, returning
  the buffer cleanly when the borrow ends.

Program image and initial storage use the same `Build`-admitted entry
provisioning through [installed program entry](../build/entry_roots.md) and
[returning UEFI entry](../build/uefi_entry.md#returning-application-versus-os-handoff),
satisfying `no_wrap` before any backing fact is imported; rejection returns all
moved bootstrap inputs. The physical entry stack is a separate execution
resource, not source-visible storage. Image sections are borrowed views beneath
the installed image root.

## Conservation and loans

The owner-unique `Measure` projection maps
`Region<AddressSpace, Access, Fill, base, length> in Backed` to normalized
half-open intervals in `IntervalSet<AddressSpace>` with proof-natural bounds.
The one-past endpoint may equal `address::Bound` even though it cannot be
represented as an `address`. [Measure conservation](measure.md) requires:

```text
parent measure = separate(all child measures)
```

`split_vacant<AddressSpace, Access, Fill, base, length>` consumes a `Backed &
Vacant` region and returns disjoint children with identical `AddressSpace`,
`Access`, and `Fill` covering it exactly; per-child containment or scalar
length sums are insufficient. When either resulting half is empty
(`length == 0`), the empty half keeps a representable `base` (such as the
parent's `base`) so splitting a region ending at `address::Bound` never
constructs an unrepresentable one-past `address`.

`merge_vacant<AddressSpace, Access, Fill, ...>` consumes two `Backed & Vacant`
inputs with matching `AddressSpace`, `Access`, and `Fill` and proves the
reverse conservation equation and all custody/loan obligations. An empty region
(`length == 0`) contributes no points and requires no address adjacency to
merge. When both inputs are non-empty, numeric adjacency alone proves neither
matching `AddressSpace`, `Access`, or `Fill` nor compatible backing, placement,
or lifetime: API types, domains, and contracts must establish those
compatibility rules explicitly. Checked operations may combine compatible
existing claims without fresh provider issuance—different origins alone never
force rejection, and equal geometry grants no authority. Failed consuming
operations return every input authority.

One-way attenuation keeps `AddressSpace` and measure while permanently
weakening `Access` (`attenuate_read_only`: `ReadWrite -> ReadOnly`) or `Fill`
(`forget_zeroed`: `ZeroFilled -> UnknownFill`, e.g., before merging a
`ZeroFilled` region with an `UnknownFill` one); merge can never restore
discarded write permission or zeroing evidence. Authority meant to return stays
in a separate claim or loan. Every access proves its full touched interval lies
inside the claim's projection. Conservative underapproximation restricts use;
backing smaller than the declared projection rejects.

Subrange loans are ordinary borrow-carrying values, not cleanup debts. Shared
loans allow shared operations; write-only exclusive loans allow non-observing
replacement; read/write exclusive loans allow mutation. Layout projection,
placed fields, and allocator-private free lists do not split owned authority,
while subranges leaving their parent's ownership domain need a conserved owned
split.

Exclusive issuance over shared backing requires consistent custody evidence:
delegations separate ranges or explicitly allow shared aliases. Provider-local
ledgers alone never prove cross-provider exclusivity. This issuance rule adds
no blanket common-ancestor restriction on checked claim transformations.

Boot handoff appends classified custody-succession edges without rewriting
backing identity or history. Successors honor preserved delegations.
Reclaimable classes become capacity only after proving no live claim overlaps
them; retained classes stay with the continuing owner; excluded classes stay
unavailable. External classification is admitted; locally tracked range checks
are derived.

Succession consumes transferred issuance authority so the old custodian cannot
reissue those classes, transferring the live ledger and unused capacity. Its
append-only evidence names classification, predecessor, successor, and any
retained custodian.

Destroying placed content returns vacant `Backed` storage without releasing it
to firmware or an OS. Implicit provider reclamation must be terminating,
infallible, non-suspending, and nonblocking. Otherwise expose explicit terminal
`release`—and, where policy allows permanent loss, `abandon`. Safety profiles
may reject abandonment; silent drops cannot hide capacity loss.

## Placement, views, and bulk transitions

`omega::core` provides collection-agnostic checked transitions over erased
`Region<AddressSpace, Access, Fill, base, length> in Backed`, `Vacant`,
`Resident<AddressSpace, Access, Value, addr>`, and
[`Each<Domain, Resident<AddressSpace, Access, Value, base + index * stride(Value)>>`](indexed_custody.md).
**Every CPU-dereferencing transition below explicitly checks `Access`,
preserves exact `AddressSpace` and `Access` (never escalating `ReadOnly` to
`ReadWrite` and never accepting `Unmapped` physical storage), and requires
active-address-space evidence for `AddressSpace`.** On single-address-space
hosted targets, the process's ambient `ActiveVirtual` space is implicitly
active with zero runtime or syntactic cost. On multi-address-space platforms
that can switch page tables (such as a kernel holding both `ProcessA` and
`ProcessB` backing), dereferencing a non-ambient `AddressSpace` requires a live
borrowed `@'active ActiveAddressSpace<AddressSpace>` witness (established by
the platform's admitted address-space activation receipt), tying any projected
borrow's lifetime to `'active` so page-table switches cannot occur while
references into that space remain live. Pure proof/metadata operations that
touch zero CPU memory (`split_vacant`, `merge_vacant`, `attenuate_read_only`,
`forget_zeroed`, `adopt_zeroed`, `retire_plain`, and all `Each` operations) do
not require `AddressSpace` to be active.

Cell stride is the native array stride for `Value`; checked mathematical
arithmetic proves `count * stride(Value)` equals the occupied byte length,
along with alignment (`align_of::<Value>()`) and non-wrapping bounds. None of
these transitions requires a specific library container type or descriptor
layout:

| Operation | Required transformation |
| --- | --- |
| `initialize` | Requires active `AddressSpace`. Consume aligned `Region<AddressSpace, ReadWrite, Fill, addr, stride(Value)> in Backed & Vacant` and an owned `Value`; write `Value` and produce `Resident<AddressSpace, ReadWrite, Value, addr>` (invalidating `ZeroFilled`). |
| `initialize_in_place` | Requires active `AddressSpace`. Consume aligned `Region<AddressSpace, ReadWrite, Fill, addr, stride(Value)> in Backed & Vacant` and an in-place initializer operating directly at `addr`; construct `Value` at `addr` without moving it and produce `Resident<AddressSpace, ReadWrite, Value, addr>` (enabling pinned/immovable construction directly in place; invalidates `ZeroFilled`). |
| `move_out` | Requires active `AddressSpace`. Consume `Resident<AddressSpace, ReadWrite, Value, addr>` for a **non-pinned** `Value`; read out the actual `Value` and return `Region<AddressSpace, ReadWrite, UnknownFill, addr, stride(Value)> in Backed & Vacant`, preserving exact `AddressSpace`. |
| `destroy_in_place` | Requires active `AddressSpace`. Consume `Resident<AddressSpace, ReadWrite, Value, addr>` for any **pinned or movable** linear/affine `Value` together with its in-place destructor; tear down `Value` in place at `addr` without moving it and return `Region<AddressSpace, ReadWrite, UnknownFill, addr, stride(Value)> in Backed & Vacant`. |
| `borrow_resident` | Requires active `AddressSpace`. Zero-instruction shared projection from runtime `addr` and `@'backing Resident<AddressSpace, Access, Value, addr>` (`Access == ReadOnly || Access == ReadWrite`) to `@'view Value` (bound to `'backing` and `'active`; valid for both pinned and movable `Value`). |
| `borrow_resident_mut` | Requires active `AddressSpace` and **non-pinned (movable) `Value`**. Zero-instruction exclusive projection from runtime `addr` and `@'backing mutable Resident<AddressSpace, ReadWrite, Value, addr>` to `@'view mutable Value` (bound to `'backing` and `'active`). |
| `borrow_pinned_mut` | Requires active `AddressSpace`. Zero-instruction non-moving exclusive view over `@'backing mutable Resident<AddressSpace, ReadWrite, Value, addr>` (valid for **pinned** `Value`), permitting in-place field observation/mutation through a restricted view ([access.md](access.md#establishment-and-retirement)) while **forbidding** whole-value move windows (`take`/`swap`/replacement) and never unwrapping to unrestricted `@mutable Value`. |
| `borrow_slice` | Requires active `AddressSpace`. Zero-instruction shared projection from runtime `(base, count)` and borrowed `@'backing Each<[0, count), Resident<AddressSpace, Access, Value, base + index * stride(Value)>>` (`Access == ReadOnly || Access == ReadWrite`) to `@'view [Value]`, preserving `result.length == count` and alignment (valid for both pinned and movable `Value`). |
| `borrow_slice_mut` | Requires active `AddressSpace` and **non-pinned (movable) `Value`**. Zero-instruction exclusive projection from runtime `(base, count)` and `@'backing mutable Each<[0, count), Resident<AddressSpace, ReadWrite, Value, base + index * stride(Value)>>` to `@'view mutable [Value]`, preserving `result.length == count`, alignment, and exclusivity (`noalias`). |
| `adopt_zeroed` | Pure proof transition (touches no CPU memory). For zero-valid plain `Value`, convert aligned `Region<AddressSpace, Access, ZeroFilled, base, count * stride(Value)> in Backed & Vacant` (`Access == ReadOnly || Access == ReadWrite`) into `Each<[0, count), Resident<AddressSpace, Access, Value, base + index * stride(Value)>>` in zero runtime instructions, preserving exact `AddressSpace` and `Access`. |
| `zero_initialize` | Requires active `AddressSpace`. For zero-valid plain `Value`, zero-fill aligned `Region<AddressSpace, ReadWrite, Fill, base, count * stride(Value)> in Backed & Vacant` and produce `Each<[0, count), Resident<AddressSpace, ReadWrite, Value, base + index * stride(Value)>>`. |
| `retire_plain` | Pure proof transition (touches no CPU memory). For plain non-linear `Value` with no cleanup obligation, convert `Each<[0, count), Resident<AddressSpace, Access, Value, base + index * stride(Value)>>` (`Access == ReadOnly || Access == ReadWrite`) back to `Region<AddressSpace, Access, UnknownFill, base, count * stride(Value)> in Backed & Vacant` in $O(1)$ (zero runtime instructions), preserving exact `AddressSpace` and `Access`. |
| `relocate` | Requires active `SrcSpace` and `DstSpace`, and **movable `Value`**. Transfer `Each<[0, count), Resident<SrcSpace, SrcAccess, Value, src + index * stride(Value)>>` (`SrcAccess == ReadOnly || SrcAccess == ReadWrite`) into compatible disjoint `Region<DstSpace, ReadWrite, DstFill, dst, count * stride(Value)> in Backed & Vacant` (eligible for bulk copy when placement permits; element-wise transfer otherwise), returning `Each<[0, count), Resident<DstSpace, ReadWrite, Value, dst + index * stride(Value)>>` and vacated source `Region<SrcSpace, SrcAccess, UnknownFill, src, count * stride(Value)> in Backed & Vacant` (preserving `SrcSpace` and `SrcAccess`). |

The following invariants govern every placement, view, and transition:

- **Active address space:** Owning `Region<AddressSpace, ReadWrite, ...>` does
  not imply `AddressSpace`'s translations are loaded on the current CPU. On
  hosted single-space targets, `ActiveVirtual` is implicitly active at zero
  cost; on multi-space platforms, dereferencing a non-ambient `AddressSpace`
  requires a live `@'active ActiveAddressSpace<AddressSpace>` witness,
  preventing dereferencing `ProcessA` while `ProcessB` is active and blocking
  address-space switches while borrows into `ProcessA` survive. Preemption and
  temporary page-table switches remain permitted while a task is suspended,
  provided `AddressSpace` is restored before execution resumes under
  [operations tied to an execution context](suspension.md#operations-tied-to-an-execution-context).
- **Permission and space preservation:** No transition can widen `ReadOnly` to
  `ReadWrite`, convert `Unmapped` physical storage into addressable storage, or
  change a region's `AddressSpace`. Adopting read-only zeroed memory produces
  `Resident<AddressSpace, ReadOnly, Value, addr>`, which permits `borrow_slice`,
  `borrow_resident`, `retire_plain` (returning `ReadOnly` vacant backing), and
  read-only source `relocate`, while rejecting `borrow_slice_mut`,
  `borrow_resident_mut`, `borrow_pinned_mut`, `move_out`, `destroy_in_place`,
  and writable destination use.
- **Pinning, generic calls, and in-place lifecycle:** Relocation and element
  extraction are semantic moves, not unrestricted byte copies. Because
  unrestricted `@mutable Value` permits temporarily moving a value out and
  restoring or swapping it under
  [borrowed-storage invariant windows](../language/ownership.md#borrowed-storage-invariant-windows),
  `borrow_resident_mut` and `borrow_slice_mut` **reject pinned values**—so a
  pinned resident can never be passed to a generic `swap<T>(a: @mutable T, b:
  @mutable T)` or any machine opening a whole-value move window. Pinned values
  are constructed directly at `addr` via **`initialize_in_place`** (or
  constructed via `initialize` and then pinned in place via a domain transition
  on `Resident`), read via `borrow_resident` / `borrow_slice`, mutated in place
  exclusively through **`borrow_pinned_mut`** (which forbids whole-value move
  windows and never unwraps to `@mutable Value`), and retired back to `Vacant`
  backing via **`destroy_in_place`**.
- **Zero-fill invalidation:** `ZeroFilled` tracks current storage contents. Any
  transition not proved to leave every byte zero—including `initialize`,
  `initialize_in_place`, mutable views, `move_out`, `destroy_in_place`,
  `retire_plain`, and `relocate`—yields `UnknownFill`. Re-establishing
  `ZeroFilled` requires an explicit zeroing operation or fresh OS-zeroed
  acquisition.
- **Zero-footprint cells:** Zero-footprint values (`stride(Value) == 0`) still
  carry explicit logical positions in `Each`; empty storage or incrementing a
  count cannot create values, and releasing backing still requires discharging
  every live cell.
- **Contiguous merge compatibility:** Merging two non-empty contiguous `Each`
  sequences of `Resident` cells into one contiguous range requires proving both
  `Each::merge` (after `Each::shift` when aligning 0-based carriers, proving
  `embed(right_base) == embed(left_base) + embed(left_count) * stride(Value)`)
  and matching `AddressSpace`, `Access`, backing compatibility, placement, and
  lifetime invariants. Empty ranges (`count == 0`) keep a representable `base`
  and require no adjacency proof.
- **Views, mutation, and slice casts:** `borrow_slice` and `borrow_slice_mut`
  provide ordinary flat `[base + index * stride]` indexing, slicing, and SIMD
  vectorization without sharding `Each` or copying payloads. Element mutation
  follows ordinary loan and restoration rules: taking a value through an
  exclusive slice opens a restoration window so the owner cannot escape with an
  unaccounted hole. Slice element domain casts follow
  [slice element domain casts](../language/domains.md#slice-element-domain-casts)
  and [mutable views](../language/domains.md#mutable-views); access and
  authority restrictions can never be cast away, even inside a window.
- **Failure and disposal:** Failed initialization cannot lose the input value
  or backing, and a partial operation must expose its actual retained custody
  rather than claiming vacancy. Releasing occupied backing must consume or
  legitimately dispose of every live value (via peeling into `move_out` or
  `destroy_in_place`, or `retire_plain` when `Value` is plain with no cleanup)
  before returning `Region in Backed & Vacant`; assigning a new count is never
  disposition, and storing a linear element in a container never makes it
  automatically droppable.
- **Single residency concept:** `Resident<AddressSpace, Access, Value, addr>`
  and explicit-policy `Resident<Placement, Value>`
  ([access.md](access.md#establishment-and-retirement)) share one single-value
  residency concept; lifting into or extracting from a unit `Each`
  (`Each::from_one` / `Each::into_one`) preserves field-level partial moves,
  non-runtime custody, loans, `AddressSpace`, `Access`, and layout
  correspondence.
- **Core memory and interpreter cost contract:** Erased `Region`, `Backed`,
  `Vacant`, `Resident`, and `Each` evidence occupies zero runtime bytes and
  requires no per-element tag, occupancy bitmap, or runtime custody table.
  Core backing split/merge and slice projection must run in **$O(1)$ time
  independent of byte length or element count** in **both** native code and the
  Psi interpreter (window-sliced backing, never $O(N)$ element cloning).
  Cleanup visits elements only when their cleanup requires it.

## Mapping and reclamation

Mapping requires independent source and destination authority in their
respective coordinate spaces (`IntervalSet<SourceSpace>` and
`IntervalSet<DestSpace>`); numeric destinations are hints only. Fixed placement
consumes owned virtual `Backed` storage; automatic placement draws from a
caller-supplied virtual-space allocator. Source custody may be owned,
shared-borrowed, or exclusive-borrowed, and the mapped range keeps that
relationship so borrowed sources cannot be reclaimed while mapped.

A mapping grant binds source/destination spaces, required rights, custody,
mapped facts, and activation/release obligations. Structural validation yields
only a pending mapping with no mapped access; mapped loans and addressable
`Access` (`ReadOnly` or `ReadWrite`) exist only after an exact provider receipt
establishes installed translations and activation facts. Shared source custody
cannot expose mutable mapped loans or `ReadWrite` access.

Unmapping consumes the addressable virtual `Region` and holds every backing
authority until an exact provider receipt proves stale translations are
released and target completion facts hold, then returns the reusable
destination and any owned source (or ends the source loan). Cross-core
invalidation may require a linear shootdown/quiescence token before reuse, with
its suspension/blocking ceiling visible to callers including interrupt roots.

Reclamation requires exclusive ownership back with no live in-language views;
Omega uses no per-access generation probe, and erased era checks cannot make
asynchronous revocation safe. Forced revocation needs an explicit fallible
provider quiescence/lifecycle protocol. On the program-local side, the checked
re-seat leg consumes the stale-revision root `Backed` region, refuses while any
retained foreign argument pins the old range, and installs replacement backing
only over identical geometry with no wider rights under a new mapping era.

Owned virtual-to-physical decomposition encodes its association in conserved
measure under [related measures](measure.md#independent-and-related-measures):
a union-of-translations mapping projects each contiguous run into a coordinate
space indexed by both address spaces and its exact offset. Separate interval or
quantity conservation cannot preserve that association.

Page tables, translation policy, activation, shootdowns, and teardown belong to
OS and provider packages. Omega owns general authority and checking rules, not
compiler-specific page-table, container, or allocator lifecycle types.
