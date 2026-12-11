# Allocation strategies

Allocation strategies are ordinary checked packages, not compiler-owned arena,
bump, slab, pool, buddy, or heap primitives. They build on qualified linear
`Extent`, exact separated split/merge and content conservation, checked layout,
access, and cleanup rules, and boundary services for acquiring backing.

The caller supplies backing and its established properties. An allocator cannot
reclassify backing as RAM, MMIO, GPU, persistent, or other storage, nor bypass
backing establishment, access, transfer, or cleanup rules through splitting or
accounting. Generic allocation does not promise an ordinary `@mutable Value`;
non-RAM backing may require an [access view](access.md).

Using held storage needs no provider reach. Acquiring fresh backing through a
boundary adds that requirement's explicit reach and evidence; the boundary name
alone adds none. A strategy may offer a fallible request leaving state
unchanged on rejection and an infallible request whose caller proves the exact
aligned capacity. Neither route manufactures storage authority from a number.

## Monotonic allocation and return

A bump allocator tracks three backing states:

| State | Meaning |
| --- | --- |
| Allocatable tail | Concrete backing unissued by the monotonic cursor. |
| Live extent | Exact storage owned by an allocation value. |
| Retired extent | Cleaned storage returned to the strategy, unavailable until reset. |

Allocation borrows the strategy exclusively for the call, splits an aligned
subextent, establishes the value, and returns its owned claim. That borrow ends
on return, letting multiple allocations coexist without new shared-mutation or
borrow-checking rules.

Release runs value cleanup and returns the exact extent as retired content
without rewinding the cursor. A release that fails to transfer the claim back
cannot restore authority or capacity. Reset must recompose the tail and every
retired extent into the original backing, proving no live allocation remains;
finishing returns that backing the same way. Bulk reclamation never substitutes
for cleaning up debt-bearing values.

[Content custody](content_custody.md) owns the source-visible conservation
contract. A counted byte residual tracks capacity; the tail extent supplies
placement. These are separate premises.

## Dense collections over allocated backing

A library `Vec<Element>` pairs a [live typed run](typed_runs.md) for its established
prefix with adjacent granted vacant backing for spare capacity, composing
compiler-realized cell operations with vacant-extent transformations:

| Operation | Checked steps |
| --- | --- |
| Push within available capacity | Call `split_vacant_extent` to take one cell's footprint from the front of spare backing; call `initialize_cell`; then merge the singleton onto the live run with `\|run\|::merge`. |
| Rejected initialization | Recover the returned vacant cell and original input value; call `merge_vacant_extents` to restore the spare tail before returning the value. The existing live run stays unchanged. |
| Pop from a nonempty vector | Call `\|run\|::split` at count minus one; extract the last singleton with `extract_cell`; merge its vacated backing onto the front of the spare tail with `merge_vacant_extents`. |

The vector's invariant ties both fields to one allocated region. Taking and
returning cells at their shared boundary supplies the adjacency facts these
calls need, and each primitive's contract carries them forward. Rejected
initialization restores spare geometry and custody; failure after partial
establishment must account for live outputs before claiming vacancy. Every
returning path restores the vector's invariant.

Growth acquires compatible backing and relocates the live run before returning
old backing under its allocation contract. If acquisition or relocation fails,
the original live run stays intact and any newly acquired backing is accounted
for. Allocation, capacity checks, growth, and recovery are ordinary library
code conserving existing allocator authority.

This layout uses no per-element occupancy tag. The live run owns all linear
values, contained loans, and cleanup obligations. Zero-sized elements still
occupy one logical cell with all their obligations despite taking zero payload
bytes. Allocation failure preserves the vector and accounts for attempted
inputs. Growth policy and fallible versus pre-proved capacity are library
choices.

Acceptance requires one integrated Vec covering linear elements, zero-sized
elements with cleanup obligations, contained loans, fallible growth, and
rejected initialization after splitting the spare tail. It must preserve
element order and exactly-once disposition, restore the spare tail on
rejection, and reject duplicate ownership or invalidated loans. Split and merge
must meet the [constant runtime cost contract](typed_runs.md#cost-and-compiler-boundary)
on both execution routes, including during element-by-element disposal.

## Reuse and fragmentation

Value cleanup, extent return, and immediate capacity reuse are separate
guarantees. Containers needing prompt reuse must ask for it rather than
imposing it on every strategy; a container can safely use monotonic allocation
while holding old buffers until reset.

Total free bytes never prove a contiguous region of the needed size exists.
Fragmented allocation stays fallible unless exact placement or reservation
evidence proves fit. A shared allocator interface must not assume bump
semantics.

## Phased workspaces and backing reuse

Zero-allocation phased workspaces (such as caller-supplied frame scratch buffers
reused across pipeline stages) remain strictly library patterns rather than a
compiler-owned `workspace` declaration or region-coloring pass:

- **Sequential phases over one backing:** Split off persistent regions from a
  caller-provided `@mutable [u8]` or linear `Extent`, then hand sub-slices or
  typed views over the remaining scratch tail to each phase in turn. Ordinary
  borrow checking already proves each phase's borrow ends before the next phase
  reuses the same bytes. A checked library `PhaseArena` (linear watermark tokens
  plus one shared `max_cut` sizing function used by both `probe()` and execution)
  eliminates manual offset arithmetic without adding language syntax.
- **Non-LIFO phase handoffs:** When `A` and `B` are live together, `A` retires
  while `B` stays live, and `C` reuses `A`'s backing, partition the workspace
  into conserved sub-extents (`[persistent | slot_B | slot_AC]`) via exact
  separated split/merge under [extent conservation](extents.md#conservation-and-loans)
  and reuse `slot_AC` once `A` releases it.
