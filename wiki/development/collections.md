# Designing collections for reproducible programs

A compiler can emit different bytes for the same source if it assigns symbol
numbers by walking hash buckets. Use a seeded map to recognize external keys,
assign typed IDs in a stable order, then index flat storage by ID. Keep bucket
order out of every observable decision.

This guide describes design choices for library authors. The
[bundled library](../../source/library/README.md) lists available packages.

## Choose the operation and state its cost

For N live entries, the bounds below assume constant-time key operations and
fixed-size values. For strings, account separately for bytes hashed, compared
or copied. Document capacity limits, failure behavior and iteration order.

| Representation | Lookup | Insertion | Conditions |
| --- | --- | --- | --- |
| Dense typed ID into a flat table | Worst-case O(1) | Worst-case O(1) append with spare capacity | Check the live range. Account separately for growth. |
| Frozen perfect hash table | Worst-case O(1) | Rebuild to change the key set | Bound hash evaluation and verify membership for unknown keys. State construction cost and seed needs separately. |
| B-tree with fixed node capacity | Worst-case O(log N) | Worst-case O(log N) | Use a stable total order and account for node allocation. |
| Seeded hash table with geometric growth | Expected O(1) | Expected amortized O(1) | State the hash family, load bound and input assumptions. A single resize can move O(N) entries. |

For example, [FixedVec](../../source/library/core/collections/fixed_vec.omg)
requires a live index for access and spare capacity for append. An index below
capacity can still point outside the live range. If IDs escape, preserve their
meaning across deletion or compaction, for example by keeping stable slots and
checking a generation before reuse.

## Make entropy and service reach explicit

Accept a seed as data or obtain it through an explicit entropy service at
construction. Keep ordinary lookup, insertion and resizing independent of
fresh entropy. If the threat model calls for reseeding, expose the operation,
the source of the new seed and the cost of rebuilding the index.

A fixed seed helps reproduce a particular implementation's behavior. The
expected bounds above average over random seed choices for inputs independent
of the seed. A known seed gives no such guarantee for chosen inputs. For
untrusted keys, use a secret seed with a suitable keyed hash. If callers can
adapt to observations, document what the design withstands. Choose an ordered
map when a worst-case comparison bound is required.

Check [service reach](../spec/language/effects.md) for each operation,
including growth, cleanup, hashing, equality, comparison and callbacks.
Declare `reaches none` only when the derived service set is empty. A map can
read a stored seed without reaching an entropy service. An empty service set
alone says nothing about iteration order.

## Intern once and replay by ID

For source names `oak, ash, oak` in source order, assign `SymbolId(0)` to
`oak` and `SymbolId(1)` to `ash`. The third occurrence reuses ID 0. Store
the two records in that order and visit them by ascending ID.

1. Establish input order before assigning IDs. For parallel parsing, merge
   occurrences by stable file order and source offset. For unordered inputs,
   define a canonical key order and a tie-breaker for conflicting records.
2. Look up each key. On a miss, use the next live index as its ID. Publish
   the mapping and record together so a failed insertion leaves no dangling ID.
3. Pass typed IDs to later stages. Use the table's defined order for output,
   diagnostics and any work queue whose order can affect results.

Test the example with two seeds, different initial capacities and reversed
worker completion. Require the same ID sequence `[0, 1, 0]`, the same two
records and byte-identical serialized output in every run. Force collisions
in a separate test to check that equality still distinguishes the two names.
For a simulation, compare state after each tick to locate the first divergence.


## Allocation strategies and dense collections

Allocation strategies, arenas, and growable collections are ordinary checked
library packages—not compiler-owned primitives. They compose
[core memory](../spec/resources/memory.md)
(`Region<AddressSpace, Access, Fill, base, length> in Backed`, `Vacant`,
`Resident<AddressSpace, Access, Value, addr>`),
[conserved measures](../spec/resources/measure.md)
(`Measure<IntervalSet<AddressSpace>>` and `Quantity<Unit>`), and
[indexed erased linear custody](../spec/resources/indexed_custody.md)
(`Each<Domain, Obligation>`). Any library may define its own carrier shapes—for
example, `Extent`, `Run<T>`, `Vec<T>`, `RingBuffer<T>`, `Slab<T>`,
`HashMap<K, V>`, `Bump`, or `Arena` in `omega::allocation`, or an entirely
different allocation library without those names.

The caller supplies `Backing` and its established properties. An allocator
cannot reclassify backing as RAM, MMIO, GPU, or persistent storage, nor bypass
backing establishment, access, transfer, or cleanup rules through splitting or
accounting. Generic allocation does not promise an ordinary `@mutable Value`;
non-RAM backing may require an
[access view](../spec/resources/access.md).

Using held storage needs no provider reach. Acquiring fresh backing through a
boundary adds that requirement's explicit reach and evidence. A strategy may
offer a fallible request leaving state unchanged on rejection and an infallible
request whose caller proves the exact aligned capacity.

### Monotonic allocation and return

A monotonic bump allocator tracks three backing states over held `Backed`
regions:

| State | Meaning |
| --- | --- |
| Allocatable tail | Concrete `Region in Backed & Vacant` unissued by the monotonic cursor. |
| Live allocation | Exact storage owned by an allocation value. |
| Retired backing | Cleaned `Region in Backed & Vacant` returned to the strategy, unavailable until reset. |

Allocation borrows the strategy exclusively for the call, splits an aligned
subregion via `Measure<IntervalSet<AddressSpace>>`, initializes the value, and
returns its owned claim. That borrow ends on return, letting multiple
allocations coexist without new borrow-checking rules.

Release runs value cleanup and returns the exact subregion as retired measure
without rewinding the cursor. Reset recomposes the tail and every retired
subregion into the original `Backed` region, proving no live allocation remains;
finishing returns that backing the same way. Bulk reclamation never substitutes
for cleaning up debt-bearing values. A byte `Quantity` remainder tracks
capacity; the tail `Backed` region supplies placement.

### Dense and sparse collections over allocated backing

A library `Vec<Element>` pairs an `[erased]` dense positional
[`Each<[0, count), Resident<AddressSpace, ReadWrite, Element, base + index * stride(Element)>>`](../spec/resources/indexed_custody.md)
for its established prefix with adjacent
`Region<AddressSpace, ReadWrite, UnknownFill, base + count * stride(Element), (capacity - count) * stride(Element)> in Backed & Vacant`
spare capacity, composing core single-cell transitions with
`IntervalSet<AddressSpace>` byte splitting and `Each` custody. Ring buffers use
`[head, capacity) ∪ [0, tail)` in a single `Each`, and sparse tables (`Slab`,
`HashMap`) use a symbolic `occupied: IntervalSet<SlotIndex>` linked to runtime
control bytes or an occupancy bitmap so punching out slot `k` uses
`remainder(occupied, [k, k + 1))` without element shifting or
`Optional<Element>` tag bloat.

| Operation | Checked steps |
| --- | --- |
| Push within available capacity | Split one cell's `stride(Element)` bytes off the front of spare `Region<AddressSpace, ReadWrite, Fill, ...> in Backed & Vacant` via `split_vacant`; call `initialize` to obtain `Resident<AddressSpace, ReadWrite, Element, addr>`; lift via `Each::from_one` at `[count, count + 1)` and merge onto the live `Each` with `Each::merge`. |
| Rejected initialization | Recover the returned vacant `Region` cell and original input value; merge the cell back onto the spare tail before returning the value. The existing live `Each` stays unchanged. |
| Pop from a nonempty vector | Split `Each` into `[0, count - 1)` and `[count - 1, count)`; extract `Resident<AddressSpace, ReadWrite, Element, addr>` with `Each::into_one`; call `move_out` (or `destroy_in_place` when retiring a pinned element) to recover vacant `Region<AddressSpace, ReadWrite, UnknownFill, ...>`; merge the vacated `Region` onto the front of the spare tail. |

**Runtime layout and tail-slack conservation:** Because `Each`, `Backing`,
`Vacant`, and `Resident` occupy zero runtime bytes, a `Vec<Element>` backed by
an exact-size or size-class allocator whose reclamation contract accepts
`capacity * stride(Element)` bytes back needs only three runtime words (`base`,
`count`, `capacity`). When a container holds a page-rounded allocation directly
(for example, a 4,096-byte OS page storing 24-byte elements yields
`capacity = 170` covering 4,080 bytes with 16 trailing bytes left over), the
container must preserve that trailing byte geometry explicitly—via a
`byte_capacity` field or an explicit trailing `Backing in Vacant` slack /
provider mapping token—so reclamation recomposes the exact original backing
without losing tail bytes.

Growth acquires compatible backing and relocates live elements via
`relocate` (for movable elements) before returning old backing under
its allocation contract. Pinned elements cannot be moved by relocation,
`move_out`, `pop`, `swap_remove`, or mutable-slice element moves/swaps; they
construct via `initialize_in_place`, mutate via `borrow_pinned_mut`, and retire
via `destroy_in_place`.
Zero-sized elements still occupy one logical cell in `Each` with all their
cleanup and loan obligations despite taking zero payload bytes.

### Reuse and fragmentation

Value cleanup, backing return, and immediate capacity reuse are separate
guarantees. Containers needing prompt reuse must ask for it rather than
imposing it on every strategy; a container can safely use monotonic allocation
while holding old buffers until reset. Total free bytes never prove a
contiguous region of the needed size exists: fragmented allocation stays
fallible unless exact placement or reservation evidence proves fit.

### Phased workspaces and backing reuse

Zero-allocation phased workspaces (such as caller-supplied frame scratch buffers
reused across pipeline stages) remain strictly library patterns rather than a
compiler-owned `workspace` declaration or region-coloring pass:

- **Sequential phases over one backing:** Split off persistent regions from a
  caller-provided `@mutable [u8]` or owned `Backing`, then hand sub-slices or
  typed views over the remaining scratch tail to each phase in turn. Ordinary
  borrow checking already proves each phase's borrow ends before the next phase
  reuses the same bytes. A checked library `PhaseArena` (linear watermark tokens
  plus one shared `max_cut` sizing function used by both `probe()` and execution)
  eliminates manual offset arithmetic without adding language syntax.
- **Non-LIFO phase handoffs:** When `A` and `B` are live together, `A` retires
  while `B` stays live, and `C` reuses `A`'s backing, partition the workspace
  into conserved subregions (`[persistent | slot_B | slot_AC]`) via exact
  separated split/merge under
  [backing conservation](../spec/resources/memory.md#conservation-and-loans)
  and reuse `slot_AC` once `A` releases it.
