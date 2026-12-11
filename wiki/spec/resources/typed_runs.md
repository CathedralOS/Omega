# Dense owned runs

A growable collection needs to own a runtime number of values without storing a
tag beside every element. `Run<Placement, Value>` provides that contract: contiguous cells
holding established values with all ownership obligations intact. `Vec<Value>` is
ordinary library code built from a live run plus adjacent vacant spare backing;
allocation strategy and growth policy are not compiler primitives.

## Carrier and establishment

`Run<Placement, Value>` is a linear core carrier with compiler-understood custody rules,
not a keyword or a special case for Vec. Its descriptor holds granted backing
and an explicit `u64` element count. Its protected `Live<Placement, Value>` qualification
means every occupied cell holds an established `Value` and the run owns that
value's complete obligations, including non-runtime fields and contained loans.

As in [resident custody](access.md#establishment-and-retirement), `Placement` is the
canonical domain-qualified type. A singleton transfer keeps the same `Placement` across
`Extent::Resident<Placement, Value>`, `Run<Placement, Value>`, and `Live<Placement, Value>`. Occurrence evidence
carries the independently selected validated layout and its correspondence,
since an access policy contains no layout. Cell footprint comes from that
established placement rather than an unconditional `size_of::<Value>()` calculation;
ordinary placement uses the native array stride for `Value`. Checked mathematical
arithmetic proves that count times footprint equals the run's occupied byte
length, along with alignment and backing compatibility. Spare capacity lies
outside that occupied range.

Zero-footprint cells still carry an explicit count and real obligations; their
positions are logical indexes even though all byte boundaries coincide. Empty
storage or incrementing a count cannot create values. An empty run owns zero
cells and may be formed from an authorized empty partition without minting
backing authority or content.

`Live` declares its authorized routes through an ordinary domain access policy.
Code cannot freely establish `Live`, cast it away, or infer it from valid bytes
and a count. `Granted` supplies backing authority, while the allocation
contract—not `Granted`—determines who receives returned storage. `Vacant` means
no live content is present, not zero initialization.

## Retained custody and transformations

A run holds opaque custody of each occupied cell without exposing individual
issuance identities in its public contract. Extraction transfers the actual
selected value and its obligations; it never mints replacement authority from a
type and count. Different cells may own distinct resources even with the same
type, and hiding identity from callers never permits dropping it from custody.

Contained loans keep their lenders and lifetimes conservatively: forgetting
permission never drops the associated obligation. Calls and control-flow joins
carry this custody summary symbolically without enumerating the runtime count.

A run does not project its cells' content as an aggregate sum. For instance, a
run of granted extents holds those claims inside until extraction or authorized
disposition—insertion is not a custody exit. Omitting an aggregate projection
neither allows duplicate extraction nor lets backing become vacant while live
elements remain.

The checked transformations are:

| Operation | Required transformation |
| --- | --- |
| Initialize one cell | Transfer an owned, established `Value` into compatible exclusive vacant backing and produce a singleton live run. |
| Extract one cell | Consume a singleton live run, returning its actual `Value` and the vacated backing. |
| Split | Partition the ordered cells at a proved index, preserving the two subsequences and their backing correspondence. |
| Merge | Concatenate compatible ordered runs with adjacent backing, retaining all custody. |
| Relocate | Transfer the cells and their obligations into compatible vacant backing, leaving the source vacant. |

The compiler realizes custody for initialize, extract, split, merge, and
relocate. Exact core declarations define these cell-transfer rules, and callers
prove their ordinary preconditions. Byte conservation, count equations, and
per-child geometry are necessary, but do not prove custody preservation on
their own. Zero-sized splits partition logical positions and counts even when
byte boundaries match, keeping every cell's obligations intact. Live loans
block any consuming transformation that would invalidate them.

Failure and rejection paths must account for every input and established output:
failed initialization cannot lose the input value or backing, and a partial
operation must expose its actual retained custody instead of claiming vacancy.
Crash and abandonment follow existing survivor rules, never invented rollback.

Relocation is a semantic move, not an unrestricted byte copy. For compatible
ordinary RAM with movable elements and a valid disjoint destination, it may
lower to a bulk memory copy without running element cleanup during the move.
Other placements require permitted element operations; an access policy does
not promise mobility, and entering a run never makes pinned elements movable.

## Split and merge contracts

`core/run.omg` declares `split<Placement, Value>` and `merge<Placement, Value>` as public, bodyless
[file-level machines](../language/machines.md#static-declarations-and-explicit-state)
supplied by the compiler. Callers invoke them as `|run|::split` and
`|run|::merge`. The [sealed catalog](../language/machines.md#supply) identifies
each by exact declaration and signature; matching a helper's name or listing it
as an issuance route confers no primitive semantics. `Run::Live<Placement, Value>` includes
both declarations among its authorized establishment routes alongside its empty,
initialization, and relocation routes.

| Primitive | Caller obligations | Custody result |
| --- | --- | --- |
| `split::<Placement, Value>(run, cut)` | Own a live run and prove `cut <= run.count`, with the backing partition and outstanding loans valid. | Consume `run`; return `RunParts<Placement, Value>` with live `left` and `right` fields owning exactly its prefix and suffix. Their counts are `cut` and the input count minus `cut`. |
| `merge::<Placement, Value>(left, right)` | Own both live runs; prove compatible placement and backing, valid backing adjacency, and that the combined count fits `u64`. | Consume both inputs; return one live run containing the actual left cells followed by the actual right cells, with their combined count and backing. |

Both operations are total once their `requires` preconditions hold; a caller
with runtime inputs can branch to establish bounds, adjacency, and
compatibility. Neither operation takes a `Role` parameter, resource-profile
argument, or provider lookup, and neither has a rejection outcome. They split
or join existing ownership without touching payloads, allocating storage, or
moving elements, so they need no supply-selecting wrapper.

Splitting and rejoining transfers original ownership straight through:

```omega
let parts: |run|::RunParts<Placement, Value> = |run|::split::<Placement, Value>(run, cut);
let whole: |run|::Run<Placement, Value> in |run|::Run::Live<Placement, Value> =
    |run|::merge::<Placement, Value>(parts.left, parts.right);
```

Each call consumes its inputs. The compiler tracks the resulting cell ranges
and retained obligations symbolically across ownership flow, calls, and joins—it
never enumerates the runtime count or keeps a runtime registry of runs.

Cutting at zero or at the full count yields an authorized empty partition plus
the unchanged occupied subsequence. Empty means zero cells. A zero-byte run
with a positive count is still occupied: merging preserves argument order and
every cell's custody, and releasing its backing still requires disposing of
those cells. Equal addresses never replace this ordered transfer.

## Views, mutation and release

Ordinary native placement over suitable Stable RAM supports `@[Value]` and
`@mutable [Value]` views over live cells with the same bounds, authority, and loan
rules as array views. Encoded, device, or incompatible placements must use
their permitted per-cell operations and cannot fabricate native slices.

Element mutation follows ordinary loan and restoration rules: replacement and
swap transfer actual values and their obligations, while taking a value through
an exclusive view opens a restoration window so the owner cannot escape with an
unaccounted hole. Dense `remove` and `swap_remove` close the gap and decrement
the count. Persistent holes require an explicit wrapper such as `Optional<Value>`,
never hidden run liveness flags.

Given a shared view `samples: @[f32 in Km]`, the
[slice element cast](../language/domains.md#slice-element-domain-casts)
`samples as [-Km]` lends the same cells as `@[f32]`. A mutable view may drop
only element domains the lender can re-establish under
[mutable views](../language/domains.md#mutable-views), and must keep or restore
original domain predicates before the loan ends. Nominal units without value
predicates need no extra check; predicate domains do. Access and authority
restrictions can never be cast away, even inside a window.

Release must consume or legitimately dispose of every live value before
returning vacant backing under the allocation contract; assigning a new length
is not disposition. A library may define affine cleanup only when full element
and backing disposal satisfies the drop contract—storing a linear element in a
collection never makes it automatically droppable.

## Cost and compiler boundary

Run payloads are dense: they require no per-element tag, runtime custody table,
occupancy bitmap, or hidden ownership update. Custody evidence is erased, and
descriptor size does not grow with element count. Payload data, counters,
allocator metadata, and cleanup effects keep their ordinary costs.

Every split and merge runs in constant time independent of element count—pure
descriptor arithmetic with no per-element access or custody walk in either
native code or the interpreter. This holds for splits inside consuming
traversals too: cleaning up `element_count` elements may take `element_count` cleanup calls, but
peeling off each cell must not scan the remaining run.

An authored disposal loop may consume one cell per iteration and keep a smaller
run. The compiler verifies that step and its loop invariant symbolically rather
than per runtime element. A cursor or remaining count is ordinary runtime
state. Swapping moves only data, popping transfers the element and updates the
descriptor, and cleanup visits elements only when their cleanup requires it.
This guarantees neither constant compile time for arbitrary proofs nor zero
destructor cost.

This mechanism is general dense-storage ownership across checking, Terminal
Psi, and native code—not a special case recognized around Vec calls. One
contract covers scalars, qualified values, sums, non-copy values, and
zero-sized obligations, and trivial custody steps may optimize away.

`Resident<Placement, Value>` stays the single-value contract. Any checked conversion
between a resident and a one-cell run must preserve field-level partial moves,
non-runtime custody, loans, layout/footprint, and excess backing. Merging the
two implementations is allowed only after those semantics match exactly,
without altering existing resident placement or retirement contracts.
