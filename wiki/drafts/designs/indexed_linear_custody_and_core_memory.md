# Indexed erased linear custody (`Each`) and OS-decoupled core memory

**Purpose:** Architecture and migration plan for removing OS, bootloader,
firmware, hardware, and library-container coupling from `omega::core` and the
compiler, unifying conserved resource measures (`Measure`: `Quantity<Unit>`,
`IntervalSet<Space>`, `empty`/`separate`/`remainder`) with general erased
indexed linear custody (`Each<Domain, Obligation>`) over canonical protected
core memory (`Region<AddressSpace, Access, Fill, base, length> in Backed`,
`Vacant`, `Resident<AddressSpace, Access, Value, addr>`,
`ActiveAddressSpace<AddressSpace>`), and establishing trust once at external
acquisition and boot/entry weld points.  
**Deletion condition:** Delete once `Measure`, `Each<Domain, Obligation>`
(dense first, then sparse/unpositioned), erased
`Region<AddressSpace, Access, Fill, base, length>` core memory domains, and
`[erased]`-field boundary/entry issuance are implemented, `Extent` and `Run<T>`
live purely in `omega::allocation`, closed OS/Cathedral issuer allowlists and
hardcoded `Run` layouts are deleted from `omega::core` and `source-rust/`, and
interpreter $O(1)$ windowed backing split/merge passes acceptance.

Governing spec sections:
[conserved measures](../../spec/resources/measure.md),
[indexed linear custody](../../spec/resources/indexed_custody.md),
[core memory](../../spec/resources/memory.md),
[access policies](../../spec/resources/access.md),
[authority and qualification](../../spec/resources/authority.md),
[provisioned storage](../../spec/resources/storage.md),
[entry roots](../../spec/build/entry_roots.md),
[collection design](../../development/collections.md#allocation-strategies-and-dense-collections),
and [documentation index](../../README.md).

## Architectural litmus test

> Delete `omega::allocation` entirely and write a brand-new allocation library
> — one that never defines anything called `Extent` or `Run` — without changing
> a single line of the language specification or compiler.

Under this design, the compiler footprint is minimal and cleanly layered:

| Responsibility | Owner |
| --- | --- |
| Linearity and erasure | Language |
| Conservation (`Measure`) and indexed custody (`Each<Domain, Obligation>`) | Language |
| Authorized issuance and checking | Compiler |
| External trust selection (`Build::bind`, `Build::select_provider`) | Build |
| Memory authority (`Region<AddressSpace, Access, Fill, base, length> in Backed`) and placement transitions | Core |
| Allocation strategies and collection representations | Libraries |
| Hardware and OS behavior | Platform packages |

## Problem

On `origin/main` (`6b267f6485027`), four concrete defects have accumulated:

1. **OS, bootloader, and device traits are hardcoded in `omega::core`.**
   `source/library/core/memory/extent.omg` defines `Extent::Granted` with a
   closed 5-route allowlist (`IssuedByAny<5, [ExtentRootProvider::grant,
   OsPageExtentProvider::grant, ProgramStorageEntry::enter,
   DeviceLoanProvider::reserve, DeviceLoanProvider::acquire]>`) and
   `Extent::Vacant` with a closed 9-route allowlist mixing `OsPageExtentProvider`
   with `Run` retirement primitives. Worse, `SystemOsPageExtentProvider::grant`
   takes an arbitrary `Extent { base, length }` from a caller rather than
   tying backing authority directly to the operation that acquires the memory.
2. **`Run<P, T>` hardcodes storage layout and placement machinery in the
   compiler.**
   `source/library/core/memory/run.omg` forces a `Placement` (`P`) argument and
   `ResourceProfileSupply<Role>` queries onto ordinary RAM collections, while
   `source-rust/subsystems/compiler/psi/semantics/src/storage/activation/run_custody.rs`
   hardcodes the nested `{ storage: Extent { base, length }, count }` field
   layout across sealed core intrinsics.
3. **Page-rounded allocations leak through `Run`.**
   `Run::initialize_zeroed` retains an entire OS page allocation inside a
   1-element `Run` (`count == 1`), bending the invariant that occupied storage
   equals `count * footprint`.
4. **Interpreter `Run::split` is $O(N)$ instead of $O(1)$.**
   In `source-rust/subsystems/interpreter/memory/providers/runs/empty_run.rs`
   (lines 420–489), `ResidentStorageSlot::Live` calls `cells.split_off(cut_index)`
   and `PlainElements` clones both halves into fresh
   `ImmutableStructuralSequence` allocations on every split, making
   element-by-element peeling $O(N^2)$ in the Psi interpreter despite the
   constant-time requirement in
   [core memory](../../spec/resources/memory.md#placement-views-and-bulk-transitions).

### Clean separation: conservation vs. custody (2×2 basis)

Conservation determines **what you are allowed to divide and recombine**
(`Measure` cancellative separation algebras: `empty`, `separate`, `remainder`,
with cancellation guaranteeing unique remainders). Custody determines **which
actual erased linear obligations survive those transformations**
(`Each<Domain, Obligation>`):

| | Unpositioned (`Quantity<Unit>`) | Positioned (`IntervalSet<Space>`) |
| --- | --- | --- |
| **Pure measure (fungible)** | `Quantity<Unit>` (capacity counts, budgets) | `IntervalSet<Space>` (vacant `Backed` regions in an address space, free physical frames) |
| **Individual erased linear obligations (`Each`)** | Orderless bag: `Each<quantity, Obligation>` (`quantity: Quantity<Unit>`) | Positional custody: `Each<occupied, Obligation(index)>` (dense `0..count`, ring buffers, sparse slabs/hash tables, interrupt handlers) |

- **Why not arbitrary user-defined authority algebras yet:** Keeping the two
  compiler-supported decidable theories (`Quantity<Unit>` and
  `IntervalSet<Space>`) covers ~99% of systems structures automatically without
  opening a general algebraic law-verification problem in the checker or
  Terminal Psi wire format.
- **Unordered bag loan extraction:** When two obligations borrowing different
  lenders (`Permit A` borrowing `driver_a`, `Permit B` borrowing `driver_b`)
  enter an unordered `Each<quantity, Permit>`, an unordered count cannot
  distinguish which one `into_one` extracts. Both the extracted permit and any
  remaining unordered `Each` therefore **conservatively retain both lenders**
  until every member of that ambiguous cohort is discharged. Positioned custody
  (`IntervalSet<Space>`) gives exact per-position loan extraction when
  statically determined by `Obligation(index)` or finite split/merge steps, and
  falls back to the same conservative union across dynamic loop joins.
- **Why positioned `IntervalSet<Space>` matters even for zero-sized values and
  hash tables:** Commutative composition alone cannot preserve `[A, B] != [B, A]`
  for zero-sized linear values borrowing different drivers, nor can an
  `IntervalSet` alone prove which key belongs to which bucket. Positioned
  `Each<occupied, Obligation(index)>` tracks exact per-position obligations
  even when physical addresses coincide, while libraries tie runtime control
  bytes or keys to `occupied` via ordinary representation invariants.

## Target architecture

```text
Omega language
    Linear ownership · Explicit [erased] bindings · Domains
    Measure: Quantity<Unit> · IntervalSet<Space> · empty · separate · remainder
    Each<Domain, Obligation>          ← genuinely new: erased linear custody over a domain
      empty · retire_empty · from_one · into_one · borrow_one · borrow_one_mut · split · merge · shift

omega::core
    Region<AddressSpace, Access, Fill, base, length> [linear, erased]  (inert geometry — zero authority)
    Access markers: Unmapped · ReadOnly · ReadWrite
    Fill markers:   UnknownFill · ZeroFilled
    Protected domains: Backed (IntervalSet<AddressSpace>) · Vacant
    Resident<AddressSpace, Access, Value, addr> / Resident<Placement, Value>
    ActiveAddressSpace<AddressSpace> (implicit ActiveVirtual for hosted apps; borrowed token on multi-space kernels)
    Collection-agnostic transitions (initialize*, move_out, destroy_in_place, borrow_resident*, borrow_pinned_mut, borrow_slice*, adopt_zeroed, zero_initialize, retire_plain, relocate)
    Ordinary generic split_vacant<AddressSpace, Access, Fill, ...> & merge_vacant<AddressSpace, Access, Fill, ...>
    Scoped stack-buffer Region<ActiveVirtual, ReadWrite, UnknownFill, base, length> in Backed & Vacant
    Generic BackingAcquisition & InitialBackingEntry seams (zero OS/Cathedral names)

build.omg
    Build::bind (installed entry handoff) · Build::select_provider (external acquisition)
    (Trust bottoms out ONCE at firmware/OS boundary)

Untrusted ordinary checked Omega (omega::allocation, Cathedral MM, custom user libraries)
    Cathedral physical frame / buddy / slab allocators
    Extent · Run<T> · Vec<T> · RingBuffer<T> · Slab<T> · HashMap<K, V> · PhaseArena
    (Zero compiler privileges, zero extra trust admission, zero hardcoded carrier names)
```

### 1. `Each<Domain, Obligation>` — erased linear custody over partitionable domains

Normative rules live in
[indexed_custody.md](../../spec/resources/indexed_custody.md). Designing `Each`
around partitionable domains ($\mathop{\ast}_{x \in \text{Domain}}
\text{Obligation}(x)$) from day one—while implementing dense `[0, count)` first
and adding sparse `IntervalSet<Space>` and unpositioned `Quantity<Unit>` bags
without reinventing the primitive—handles every collection shape uniformly:

```text
// 1. Unpositioned linear permits (orderless bag; quantity: Quantity<Permits>)
data PermitBag [linear] {
    count: u64;
    permits [erased]: Each<count as Quantity<Permits>, WakePermit>;
}

// 2. Dense contiguous collection (specialization: Domain == [0, count))
data CustomSliceOwner<AddressSpace, Access, Value> [linear] {
    base: address;
    count: u64;
    live [erased]: Each<[0, count), Resident<AddressSpace, Access, Value, base + index * stride(Value)>>;
}

// 3. Sparse interrupt registrations (zero RAM, addresses, or allocators)
data InstalledHandlers [linear] {
    occupied [erased]: IntervalSet<InterruptVector>;
    handlers [erased]: Each<occupied, InstalledHandler<index>>;
}

// 4. Sparse occupied hash-table or slab slots (holes without Optional<T> tags)
data CustomSlab<AddressSpace, Value> [linear] {
    base: address;
    capacity: u64;
    occupied_bitmap: Bitmap; // runtime metadata tied by invariant to `occupied`
    occupied [erased]: IntervalSet<SlotIndex>;
    live [erased]: Each<occupied, Resident<AddressSpace, ReadWrite, Value, base + index * stride(Value)>>;
    vacant [erased]: Each<remainder([0, capacity), occupied),
        Region<AddressSpace, ReadWrite, UnknownFill, base + index * stride(Value), stride(Value)>
            in Backed & Vacant>;
}
```

### 2. Canonical protected core memory (`Region<AddressSpace, Access, Fill, base, length> in Backed`)

Normative rules live in [memory.md](../../spec/resources/memory.md). Putting
`AddressSpace`, `Access`, and `Fill` directly as ordinary type indices on
erased `Region` (and `AddressSpace`, `Access` on `Resident`) eliminates every
contract gap with zero compiler special-casing:

- `Region<AddressSpace, Access, Fill, base, length>` is inert
  `[linear, erased]` geometry—never authority by itself.
- `Region<AddressSpace, Access, Fill, base, length> in Backed` is the **sole
  canonical protected backing authority**, sealed via `Issuance::Only` and
  projecting into **`IntervalSet<AddressSpace>`**—so Process A virtual
  `0x1000`, Process B virtual `0x1000`, and `PhysicalRam` `0x1000` live in
  distinct coordinate spaces and cannot be mixed by `separate` or `remainder`.
- **`Resident<AddressSpace, Access, Value, addr>` retains both `AddressSpace`
  and `Access`:**
  - Adopting read-only zeroed memory (`Access = ReadOnly, Fill = ZeroFilled`)
    produces `Resident<AddressSpace, ReadOnly, Value, addr>`, which permits
    `borrow_slice`, `borrow_resident`, `retire_plain` (returning `ReadOnly`
    vacant backing), and read-only source `relocate`, while **rejecting**
    `borrow_slice_mut`, `borrow_resident_mut`, `borrow_pinned_mut`, `move_out`,
    `destroy_in_place`, or any escalation to `ReadWrite`.
  - Unmapped physical RAM (`Access = Unmapped`) rejects all ordinary-RAM
    transitions until mapped into `ReadOnly` or `ReadWrite`.
- **Active address-space witness (`ActiveAddressSpace<AddressSpace>`):** Owning
  `Region<ProcessA, ReadWrite, ...>` does not mean `ProcessA`'s page tables are
  currently active. Hosted single-space applications treat `ActiveVirtual` as
  implicitly active at zero cost; multi-space kernels switching page tables
  require a borrowed `@'active ActiveAddressSpace<AddressSpace>` witness on
  every CPU-dereferencing transition, binding projected borrows to `'active` so
  switching page tables while references survive (or dereferencing `ProcessA`
  while `ProcessB` is active) rejects—while permitting preemption/suspension as
  long as `AddressSpace` is restored before execution resumes
  ([suspension.md](../../spec/resources/suspension.md#operations-tied-to-an-execution-context)).
  Pure proof transitions (`split_vacant`, `merge_vacant`, `adopt_zeroed`,
  `retire_plain`, `Each`) need no active-space witness.
- **Single-cell borrowing for sparse tables & pinned residents:**
  `Each::borrow_one` / `Each::borrow_one_mut` (given proved `[k, k + 1) ⊆
  occupied`) compose with `borrow_resident` / `borrow_resident_mut` (movable
  values) or `borrow_pinned_mut` (pinned values) in zero runtime instructions.
- **Ordinary generic preservation on `split_vacant` / `merge_vacant`:**
  `split_vacant<AddressSpace, Access, Fill, base, length>` preserves
  `AddressSpace`, `Access`, and `Fill` across both halves using ordinary Omega
  generics—no compiler special-casing. One-way attenuations
  (`attenuate_read_only`: `ReadWrite -> ReadOnly`; `forget_zeroed`: `ZeroFilled
  -> UnknownFill`) weaken explicitly.
- **Zero-fill invalidation by type:** Every potentially nonzero transition
  (`initialize`, `initialize_in_place`, `move_out`, `destroy_in_place`,
  `retire_plain`, `relocate`) outputs `Fill = UnknownFill`.
- **Complete in-place pinned lifecycle (no escape through `@mutable`):**
  Because unrestricted `@mutable Value` allows temporarily moving a value out
  under `ownership.md#borrowed-storage-invariant-windows`, `borrow_resident_mut`
  and `borrow_slice_mut` **reject pinned values**—so a pinned resident can
  never be passed to a generic `swap<T>(a: @mutable T, b: @mutable T)`. Pinned
  values construct via **`initialize_in_place`**, read via `borrow_resident` /
  `borrow_slice`, mutate in place exclusively via **`borrow_pinned_mut`**
  (which forbids whole-value move windows and never unwraps to `@mutable
  Value`), and tear down via **`destroy_in_place`** returning
  `Region<AddressSpace, ReadWrite, UnknownFill, addr, stride(Value)> in Backed
  & Vacant`.

### 3. Minimal trust weld points — worked-through examples

Trust bottoms out **once** at external acquisition or installed entry.
**No allocator subdividing already-owned RAM needs to be trusted.**

#### Worked example A: Cathedral — trusted firmware handoff, untrusted physical frame allocator

```text
// 1. omega::core/memory/region.omg (zero OS, UEFI, or Cathedral names)
public data Unmapped {}
public data ReadOnly {}
public data ReadWrite {}

public data UnknownFill {}
public data ZeroFilled {}

public data Region<AddressSpace, Access, Fill, base: address, length: u64> [linear, erased] {}

public domain Region<AddressSpace, Access, Fill, base, length>::Backed
    requires no_wrap(base, length)
    access IssuedByAny<10, [
        |reflect|::callable(BackingAcquisition::acquire),
        |reflect|::callable(InitialBackingEntry::enter),
        |reflect|::callable(VirtualMapping::activate),
        |reflect|::callable(move_out),
        |reflect|::callable(destroy_in_place),
        |reflect|::callable(retire_plain),
        |reflect|::callable(split_vacant),
        |reflect|::callable(merge_vacant),
        |reflect|::callable(attenuate_read_only),
        |reflect|::callable(forget_zeroed)
    ]>;

// Owner-unique Measure projection into IntervalSet<AddressSpace>:
// distinct spaces (ProcessA::Virtual, ProcessB::Virtual, PhysicalRam) never mix.

public domain Region<AddressSpace, Access, Fill, base, length>::Vacant
    access IssuedByAny<9, [
        |reflect|::callable(BackingAcquisition::acquire),
        |reflect|::callable(InitialBackingEntry::enter),
        |reflect|::callable(move_out),
        |reflect|::callable(destroy_in_place),
        |reflect|::callable(retire_plain),
        |reflect|::callable(split_vacant),
        |reflect|::callable(merge_vacant),
        |reflect|::callable(attenuate_read_only),
        |reflect|::callable(forget_zeroed)
    ]>;

// Ordinary generic vacant split: preserves exact `AddressSpace`, `Access`, and
// `Fill` on both halves with zero compiler special-casing.
// When `cut == length`, the empty right half keeps `base` so splitting at
// `address::Bound` never constructs an unrepresentable one-past `address`.
public machine split_vacant<AddressSpace, Access, Fill, base: address, length: u64>(
    region: Region<AddressSpace, Access, Fill, base, length> in Backed & Vacant,
    cut: u64,
    right_base: address
) -> (
    Region<AddressSpace, Access, Fill, base, cut> in Backed & Vacant,
    Region<AddressSpace, Access, Fill, right_base, length - cut> in Backed & Vacant
)
    requires cut <= length
    requires (cut == length && right_base == base) ||
             (cut < length && right_base == base + cut)
    reaches none;
```

```text
// 2. cathedral/build.omg (binds the firmware entry slot ONCE using Build::bind per entry_roots.md)
Build::bind(
    builder,
    |boot|::CathedralTarget::PhysicalEntry,
    |kernel|::cathedral_entry
);
```

```text
// 3. cathedral/mm/frame_allocator.omg — 100% UNTRUSTED ordinary checked Omega!
// Zero `boundary` declarations, zero `Unsafe`, zero edits to omega::core.
// Note: holds `Access = Unmapped` in `PhysicalRam`, so calling `initialize` or
// `borrow_slice` directly on a physical frame rejects at compile time until an
// admitted mapping establishes `ReadOnly` or `ReadWrite` in a virtual space!
public data PhysicalRam {}

public data PhysicalFrame [linear] {
    base: address;
    region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, base, 4096u64>
        in Backed & Vacant;
}

public data FramePool [linear] {
    free_base: address;
    free_length: u64;
    free_region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, free_base, free_length>
        in Backed & Vacant;
}

public data PopFrameOutcome [linear] {
    case Allocated(frame: PhysicalFrame, pool: FramePool);
    case Exhausted(pool: FramePool);
}

public machine pop_frame(pool: FramePool) -> PopFrameOutcome
    reaches none
{
    if pool.free_length < 4096u64 {
        return PopFrameOutcome::Exhausted { pool: pool };
    }
    let frame_base: address = pool.free_base;
    let remaining_length: u64 = pool.free_length - 4096u64;
    let next_base: address =
        if remaining_length == 0u64 { frame_base } else { frame_base + 4096u64 };
    let (frame_region, tail_region) =
        |core_memory|::split_vacant::<PhysicalRam, Unmapped, UnknownFill>(
            pool.free_region,
            4096u64,
            next_base
        );
    return PopFrameOutcome::Allocated {
        frame: PhysicalFrame {
            base: frame_base,
            region: frame_region
        },
        pool: FramePool {
            free_base: next_base,
            free_length: remaining_length,
            free_region: tail_region
        }
    };
}
```

#### Worked example B: Hosted OS — trusted `VirtualAlloc`/`mmap`, untrusted allocators

```text
// omega::core/memory/backing.omg (generic acquisition seam)
public data AcquiredRegion<AddressSpace, Access, Fill, Ticket> [linear] {
    base: address;
    length: u64;
    region [erased]: Region<AddressSpace, Access, Fill, base, length> in Backed & Vacant;
    ticket: Ticket;
}

public data BackingOutcome<AddressSpace, Ticket, Failure> [linear] {
    case Acquired(mapping: AcquiredRegion<AddressSpace, ReadWrite, UnknownFill, Ticket>);
    case AcquiredZeroed(mapping: AcquiredRegion<AddressSpace, ReadWrite, ZeroFilled, Ticket>);
    case Failed(reason: Failure);
}

// `Role` separates independent suppliers; `Host` enforces initial-call authority;
// `Request` specifies size/alignment/flags—never an arbitrary caller address.
public boundary trait BackingAcquisition<Role, AddressSpace, Host, Request, Ticket, Failure> {
    machine acquire(host: @mutable Host, request: Request)
        -> BackingOutcome<AddressSpace, Ticket, Failure>
        crashes? Trap
        crashes? Abort;
}
```

In `omega::system`, `VirtualAlloc` (Windows) and `mmap` (POSIX) implement
`BackingAcquisition` for `ActiveVirtual` and return `AcquiredZeroed`
(`Region<ActiveVirtual, ReadWrite, ZeroFilled, base, length> in Backed &
Vacant`, eligible for 0-instruction `adopt_zeroed`, with `ActiveVirtual`
implicitly active at zero cost). Every allocator and container below that
boundary is 100% untrusted ordinary checked Omega.

## Performance and layout requirements

| Operation | Required cost | Notes |
| --- | --- | --- |
| `Each` / `Region` / `Backed` / `Vacant` / `Resident` evidence | **0 runtime bytes** | Completely erased; runtime descriptors supply `base`/`length`/`count` |
| Proof-only `Each` ops (`empty`, `retire_empty`, `from_one`, `into_one`, `borrow_one*`, `split`, `merge`, `shift`) | **0 runtime instructions** | Erased custody adds zero runtime work; libraries choose and pay only for their own executable structures |
| Core backing split / merge & slice projection | **$O(1)$** | Both native code and Psi interpreter (window-sliced backing, replacing `empty_run.rs`'s $O(N)$ cloning) |
| Indexing, mutation, SIMD | **Ordinary `[base + index * stride]`** | Via zero-instruction `borrow_slice` / `borrow_slice_mut`; never shards `Each` |
| `adopt_zeroed` on `ZeroFilled` addressable backing | **0 runtime instructions** | Preserves zero-cost fresh OS page adoption and exact `Access` (`ReadOnly` stays `ReadOnly`) |
| `retire_plain` | **$O(1)$ / 0 instructions** | No drop loop for plain non-linear `Value` without cleanup; preserves exact `AddressSpace` and `Access` |
| `relocate` | **Bulk `memcpy`** | Eligible for bulk copy into disjoint `ReadWrite` destination for movable `Value`; preserves source `AddressSpace` and `Access` |
| Linear / pinned element disposal (`move_out` / `destroy_in_place`) | **Cleanup work only** | $O(1)$ per peeled cell in both native and Psi |

Library-level allocator patterns, `Vec`/`Slab`/`HashMap` choreography,
`PhaseArena`, and page-direct `4096 % 24 == 16` tail-slack conservation are
documented in
[collection design](../../development/collections.md#allocation-strategies-and-dense-collections).

## Separate research roadmap (Rattle-inspired backend work)

Comparing against `anthropics/rattle` reinforces this architecture (`Vec<T>`
pairing an ordinary 3-word runtime representation with ghost sequence custody,
and keeping OS world assumptions strictly out of core memory logic). Two
deeper backend capabilities from Rattle—explicit weak-memory modeling
(x86-TSO store buffers and ARMv8-A weak ordering beyond our current sequential
interpreted fence model in `inline_assembly.md`) and formal MIR/Terminal-Psi to
machine-byte refinement proofs—remain valuable **independent** backend research
items rather than blockers on this core memory cleanup.

## Migration plan and compiler work items

1. **Additional compiler work explicitly required beyond `Each`:**
   - **Erased-field boundary/entry issuance**
     ([authority.md#establishment-routes](../../spec/resources/authority.md#establishment-routes)):
     extend boundary/entry route issuance and verifier receipts so an
     `[erased]` field of an owned result or installed entry carrier (such as
     `Region<AddressSpace, Access, Fill, base, length> in Backed & Vacant`
     indexed by sibling executable fields) can receive authorized qualification
     directly.
   - **Erased value-indexed `Region<AddressSpace, Access, Fill, base, length>`**
     under
     [generics.md#runtime-index-identity-and-storage](../../spec/language/generics.md#runtime-index-identity-and-storage)
     with `Measure<IntervalSet<AddressSpace>>`.
   - **Core vocabulary rename:** update `Content` → `Measure`,
     `CountedQuantity` → `Quantity`, and `residual` → `remainder` in
     `source-rust/` and `source/` alongside the core memory migration.
2. **Phased implementation order:**
   - **(a)** Fix interpreter $O(N)$ split in `empty_run.rs` to $O(1)$ window
     slicing.
   - **(b)** Implement `[erased]`-field issuance and erased
     `Region<AddressSpace, Access, Fill, base, length>` +
     `Resident<AddressSpace, Access, Value, addr>` +
     `ActiveAddressSpace<AddressSpace>` with protected `Backed`
     (`IntervalSet<AddressSpace>`) and `Vacant` in the lowered-form checker,
     plus `split_vacant`, `merge_vacant`, `attenuate_read_only`,
     `forget_zeroed`, `initialize_in_place`, `borrow_pinned_mut`, and
     `destroy_in_place`.
   - **(c)** Implement `Each<Domain, Obligation>`—starting with dense
     positional `[0, count)` + `shift` + `borrow_one*`, then enabling general
     sparse `IntervalSet<Space>` domains and unpositioned `Quantity<Unit>` bags
     (with conservative loan retention on extraction) over the same IR/checker
     summary.
   - **(d)** Move `Extent` and `Run<T>` into `omega::allocation` (or any
     replacement library), implement collection-agnostic `adopt_zeroed` /
     `zero_initialize` / `retire_plain` / `relocate` / `destroy_in_place`, and
     bind `Backed` establishment at OS `VirtualAlloc`/`mmap` and `Build::bind`
     boot/entry handoff.
   - **(e)** Delete `OsPageExtentProvider`, `ProgramStorageEntry`,
     `DeviceLoanProvider`, `Extent`, `Run`, and hardcoded `RunDescriptorFields`
     from `omega::core` and `source-rust/`.

## Acceptance criteria

- **Litmus test (allocation-library independence):** A standalone test package
  implementing a custom arena and custom growable collection directly over
  `Region<AddressSpace, ReadWrite, Fill, base, length> in Backed & Vacant`,
  `Resident<AddressSpace, ReadWrite, Value, addr>`, and `Each`—with zero
  imports from `omega::allocation` and no `Extent` or `Run` type—compiles and
  passes both native and Psi execution.
- **Address-space separation, active-space checks, permission preservation & `Unmapped` twins:**
  - Combining `Region<ProcessA::Virtual, ...> in Backed`,
    `Region<ProcessB::Virtual, ...> in Backed`, or
    `Region<PhysicalRam, ...> in Backed` via `separate` or `merge_vacant`
    rejects; `Resident<ProcessA::Virtual, ...>` extraction recovers
    `ProcessA::Virtual` (never `ProcessB::Virtual`).
  - On a multi-space kernel holding both `ProcessA` and `ProcessB`,
    dereferencing `ProcessA`'s `Resident` while only
    `@ActiveAddressSpace<ProcessB>` is live rejects; switching page tables
    while an `@'active` borrow into `ProcessA` is live rejects; preemption
    while suspended with `ProcessA` restored before resume succeeds; pure proof
    `split_vacant` on inactive `ProcessA` succeeds.
  - Calling `initialize`, `borrow_slice`, or `adopt_zeroed` on `Access =
    Unmapped` physical RAM rejects; subdividing it inside an untrusted checked
    frame allocator via `split_vacant` succeeds with zero `boundary`
    declarations.
  - Adopting read-only zeroed memory (`Access = ReadOnly, Fill = ZeroFilled`)
    into `Each<..., Resident<AddressSpace, ReadOnly, Value, ...>>` allows
    `borrow_slice`, `borrow_resident`, and `retire_plain` (returning `ReadOnly`
    + `UnknownFill` backing), and **rejects** `borrow_slice_mut`,
    `borrow_resident_mut`, `borrow_pinned_mut`, `move_out`, `destroy_in_place`,
    or any attempt to treat the returned backing as `ReadWrite`.
- **Zero-fill invalidation & pinned in-place lifecycle twins:**
  - `initialize`, `initialize_in_place`, `move_out`, `destroy_in_place`,
    `retire_plain`, and `relocate` yield `Fill = UnknownFill`, so a subsequent
    `adopt_zeroed` without re-zeroing rejects.
  - A pinned linear `Value` constructs directly via `initialize_in_place`,
    reads via `borrow_resident`, mutates in place via `borrow_pinned_mut`,
    **rejects** `borrow_resident_mut`, `borrow_slice_mut`, passing to a generic
    `swap<T>(a: @mutable T, b: @mutable T)`, `move_out`, and `relocate`, and
    tears down cleanly via `destroy_in_place` to recover
    `Region<AddressSpace, ReadWrite, UnknownFill, ...> in Backed & Vacant`.
- **Non-memory positioned & unpositioned `Each` tests:**
  - Positioned: `Each<occupied, InstalledHandler<index>>` carrying linear
    deactivation obligations and distinct driver loans (`driver_a` at index `0`,
    `driver_b` at index `1`), verifying exact per-position loan extraction when
    statically tracked, conservative union fallback after a dynamic loop join
    mixing `driver_a` and `driver_b` under one uniform type, and extracted
    loans surviving `retire_empty`.
  - Unpositioned (including heterogeneous loans): inserting `Permit A`
    (borrowing `driver_a`) and `Permit B` (borrowing `driver_b`) into an
    unordered `Each<quantity, Permit>` (`quantity: Quantity<Permits>`) verifies
    linear non-duplication, commutative bag split/merge, conservative retention
    of **both** `driver_a` and `driver_b` on extraction until the ambiguous
    cohort is discharged, and `quantity == 0` disposal via `retire_empty`.
  - Sparse: `Each<occupied, Resident<AddressSpace, ReadWrite, Value, base + index * stride>>`
    borrowing an arbitrary occupied slot via `Each::borrow_one` /
    `Each::borrow_one_mut` + `borrow_resident` / `borrow_resident_mut`, and
    punching out slot `[k, k + 1)` via `remainder(occupied, [k, k + 1))`.
- **Integrated `Vec<T>` in `omega::allocation`:** Passes positive and negative
  twins for linear elements, zero-sized linear elements (preserving `[A, B] !=
  [B, A]`), contained loans, one-past `address::Bound` empty splits,
  incompatible-backing merge rejection, pinned non-relocatability and in-place
  destruction, fallible growth, rejected initialization, and
  `4096 % 24 == 16` page tail-slack reclamation.
- **Zero OS/Cathedral/container references in `omega::core`:**
  `OsPageExtentProvider`, `ProgramStorageEntry`, `DeviceLoanProvider`, `Extent`,
  and `Run` are removed from `source/library/core/memory/`, and no standalone
  integer-to-authority `establish(base, length)` escape hatch exists.
- **$O(1)$ core backing split/merge in both routes:** Verified constant-time
  core backing split/merge in both native execution and the Psi interpreter
  (no per-split sequence cloning).
