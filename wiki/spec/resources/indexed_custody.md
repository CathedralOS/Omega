# Indexed erased linear custody

Omega separates two orthogonal resource problems:

- **[Conserved measures](measure.md)** (`Measure`) determine *what you are
  allowed to divide and recombine*, using cancellative separation algebras
  (`empty`, `separate`, `remainder`) with two compiler-supported decidable
  theories: `Quantity<Unit>` (unpositioned magnitude) and `IntervalSet<Space>`
  (positioned natural intervals in a coordinate space `Space`).
- **Indexed erased linear custody (`Each<Domain, Obligation>`)** determines
  *which actual erased linear obligations survive those partitions*
  ($\mathop{\ast}_{x \in \text{Domain}} \text{Obligation}(x)$).

Together they form a single 2×2 resource matrix with no ad-hoc container
primitives:

| | Unpositioned (`Quantity<Unit>`) | Positioned (`IntervalSet<Space>`) |
| --- | --- | --- |
| **Pure measure (fungible, no per-item obligations)** | `Quantity<Unit>` (capacity counts, budgets) | `IntervalSet<Space>` (vacant `Backed` regions in an address space, free physical frames) |
| **Individual erased linear obligations (`Each`)** | Orderless bag: `Each<quantity, Obligation>` (where `quantity: Quantity<Unit>`) | Positional custody: `Each<occupied, Obligation(index)>` (dense zero-based indices, ring buffers, sparse tables/slabs, interrupt handlers) |

`Each<Domain, Obligation>` knows nothing about addresses, strides, RAM, backing
authority, access permissions, or allocators. Any package managing runtime-sized
erased linear obligations—whether dense memory cells in
[core memory](memory.md), sparse occupied hash-table or slab slots, installed
interrupt handlers carrying independent driver loans, or an unordered bag of
linear permits—uses the same primitive.

## Domains, representation, and index fragment

- **Partitionable domain (`Domain`):** `Domain` ranges over Omega's
  compiler-supported cancellative separation algebras (`Quantity<Unit>` or
  `IntervalSet<Space>`). Arbitrary user-defined authority algebras are deferred
  until a concrete customer requires them; keeping the built-in decidable
  theories avoids introducing unchecked or undecidable algebraic proof
  obligations into resource partitioning.
  - **Positioned (`IntervalSet<Space>`):** Every logical position `index` in
    `Domain` owns its own exact erased linear obligation `Obligation(index)`.
    Dense contiguous sequences are simply the special case `Domain == [0,
    count)`; ring buffers use `[head, capacity) ∪ [0, tail)`; sparse tables and
    slabs use an arbitrary symbolic `occupied: IntervalSet<Space>` with
    single-element extraction `{k} = [k, k + 1)`. Even when physical addresses
    coincide (such as zero-sized values), distinct logical positions retain
    distinct obligations and preserve position-to-obligation correspondence.
    `IntervalSet<Space>` tracks *which* logical positions are occupied; tying
    runtime metadata (such as hash-table control bytes or keys) to `occupied`
    belongs to the library's own representation invariants.
  - **Unpositioned (`Quantity<Unit>`):** Every unit of `quantity` owns one
    individually established erased linear `Obligation` with no distinguishing
    position. Composition is commutative (`[A, B] == [B, A]`) while linearity
    still forbids duplication (`[A, A]` rejects) and silent drops
    (`retire_empty` requires `quantity == 0`).
- **Erased obligations only:** `Obligation` must be an erased
  (zero-runtime-byte) linear type. `Each` carries zero runtime bytes and cannot
  store runtime payload values directly. Under
  [explicit erased bindings](../proofs/contracts.md#explicit-erased-bindings),
  all executable data (counts, addresses, handles, vector numbers, occupancy
  bitmaps) must live in actual runtime arguments or struct fields—never
  extracted from an erased `Each` domain or index.
- **Closed index fragment:** For positioned domains, index expressions inside
  `Obligation(index)` belong to the same closed, effect-free, first-order
  arithmetic fragment permitted in
  [`Measure::project`](measure.md#projection-and-algebra): subject fields,
  runtime-scalar embedding into proof integers, and closed proof arithmetic,
  with no branches, loops, allocation, effects, hidden state, or arbitrary
  helper calls.
- **Composition with runtime data:** `Each` may occupy `[erased]` fields of
  ordinary `data` records alongside the executable descriptor fields (counts,
  bases, cursors, control tables) that link `Domain` to runtime state.

## Operations and contracts

`Each<Domain, Obligation>` exposes five consuming custody operations plus
zero-cost positional reindexing and single-position borrowing:

| Operation | Preconditions | Custody result |
| --- | --- | --- |
| `empty` / `retire_empty` | `retire_empty` requires `Domain == empty` and no active loans. | `empty` introduces `Each<empty, Obligation>`; `retire_empty` discharges it. Dropping or discarding a non-empty `Each` rejects. |
| `from_one` | Own one `Obligation` (unpositioned) or one `Obligation(k)` (positioned). | Consume the obligation and yield `Each<1, Obligation>` (unit `Quantity<Unit>`) or `Each<[k, k + 1), Obligation>`. |
| `into_one` | Own `Each` with no active loans and proved unit domain (`quantity == 1` or `Domain == [k, k + 1)`). | Consume `Each` and return the actual owned `Obligation` (or `Obligation(k)`) with all of its obligations and loans intact. |
| `split(each, left_domain, right_domain)` | Own `each: Each<Domain, Obligation>` with no active loans and prove `Domain == separate(left_domain, right_domain)`. | Consume `each` and yield `(Each<left_domain, Obligation>, Each<right_domain, Obligation>)`. |
| `merge(left, right)` | Own `left: Each<left_domain, Obligation>` and `right: Each<right_domain, Obligation>` with no active loans and prove `combined == separate(left_domain, right_domain)`. | Consume both inputs and yield `Each<combined, Obligation>`. |
| `shift(each, delta)` *(positioned only)* | Own `each: Each<Domain, Obligation>` (`Domain: IntervalSet<Space>`) with no active loans and prove every translated point `index + delta` stays non-negative (or in bounds for subtraction). | Consume `each` and yield `Each<translate(Domain, delta), j -> Obligation(j - delta)>` in zero runtime instructions, preserving every logical obligation bijectively. |
| `borrow_one(@'a each, k)` / `borrow_one_mut(@'a mutable each, k)` *(positioned only)* | Borrow `@'a Each<Domain, Obligation>` (or `@'a mutable Each<Domain, Obligation>`) and prove `[k, k + 1) ⊆ Domain`. | Project `@'a Obligation(k)` (or `@'a mutable Obligation(k)`) in zero runtime instructions without splitting or moving `each`, enabling in-place observation and mutation of sparse tables and pinned residents. |

Because `separate(empty, domain) == domain` and `separate(domain, empty) ==
domain`, empty `Each` is automatically the two-sided identity element for
`merge` without requiring a separate index-match proof for the empty side.

`Each::split` uniformly covers contiguous prefix/suffix cuts (`[0, count) ==
separate([0, cut), [cut, count))`), ring-buffer segment splits, and sparse
single-slot extraction (`occupied == separate([k, k + 1), remainder(occupied,
[k, k + 1)))`). `Each::shift` lets libraries rebase a non-zero slice such as
`[cut, count)` to `[0, count - cut)` when constructing 0-based carriers, or
align two independent 0-based carriers before `Each::merge`.

`Each::merge` preserves whatever obligations it contains without understanding
domain-specific semantics. Memory adjacency, backing compatibility, access
permissions, or provider lifetimes are checked by the obligation's own domain
or library contracts, never by `Each::merge`. Two independently established
obligations with different lenders or teardown requirements may still be
collected together in one `Each` whenever their domain separates and their
obligation predicate matches.

All operations above are total once their preconditions hold: none touches
runtime payloads, allocates storage, calls a provider, or has a runtime
rejection outcome.

## Ordered custody and loans

- **Uniqueness and positional correspondence:** Linearity prevents duplication
  (`[A, B] != [A, A]`) and silent drops (`retire_empty` requires `Domain ==
  empty`) in both positioned and unpositioned domains. In positioned domains,
  every index `k` tracks the exact obligation established at `k` (`[A, B] !=
  [B, A]` even for zero-byte obligations at identical physical addresses).
- **No replacement minting:** `into_one` transfers an actual obligation held in
  `Each`; it never synthesizes replacement authority from a type and count or
  index.
- **Conservative loan retention inside `Each`:** While obligations remain inside
  `Each`, `Each` conservatively retains the lenders and lifetimes of every
  remaining element across `split`, `merge`, `shift`, calls, and control-flow
  joins. Forgetting permission never drops an obligation.
- **Loan retention on extraction (positioned vs. unpositioned):**
  - In a **positioned** domain (`IntervalSet<Space>`), extracting `[k, k + 1)`
    via `into_one` gives **exact per-position loan extraction** whenever the
    lender is determined by `Obligation(index)` or statically tracked across
    finite split/merge steps. When a dynamic branch or loop join inserts
    obligations with heterogeneous lenders under one uniform `Obligation(index)`
    type (where a symbolic checker that never enumerates runtime cardinality
    cannot distinguish which lender resides at runtime index `k`), extraction
    falls back to the **conservative union of candidate lenders** from that
    joined cohort.
  - In an **unpositioned** domain (`Quantity<Unit>`), an unordered count cannot
    distinguish which member was extracted when members carry different lenders
    (for example, `Permit A` borrowing `driver_a` and `Permit B` borrowing
    `driver_b`). Both the extracted obligation and any remaining unpositioned
    `Each` therefore **conservatively retain the union of candidate lenders**
    from that bag until every member of the ambiguous cohort is discharged.
  - In every case, retiring a remaining empty `Each` never terminates the loans
    of values already extracted from it.
- **Borrowing exclusion:** Borrowing `@Each` or `@mutable Each` excludes
  consuming operations (`split`, `merge`, `shift`, `into_one`, `retire_empty`)
  for the duration of the loan.
- **No aggregate `Measure` projection:** `Each` does not project a sum of
  measures over its elements. Placing measure-bearing obligations inside `Each`
  is not a custody exit and neither enables duplicate extraction nor releases
  backing while live obligations remain.
- **Failure and partial-operation accounting:** Compound operations built on
  `Each` must account for every input and established output on failure paths,
  exposing actual retained custody rather than inventing rollback. Crashes and
  abandonment follow existing survivor rules.

## Cost and checking contract

- **Zero runtime cost for erased custody:** `Each` occupies zero runtime bytes,
  adds no per-element tag, occupancy bitmap, or runtime custody table, and
  emits zero runtime instructions for `empty`, `retire_empty`, `from_one`,
  `into_one`, `split`, `merge`, `shift`, `borrow_one`, and `borrow_one_mut`.
- **Library-owned executable cost:** The language guarantees that erased `Each`
  custody contributes zero runtime work; each library chooses the executable
  data structures paired with `Each` and pays only their own costs (for
  example, a flat contiguous descriptor splits in $O(1)$, whereas a library
  maintaining a secondary index pays the cost of updating that index).
- **Symbolic traversal and sparse checking:** An authored consuming loop may
  peel one obligation per iteration (`split` off a unit domain, then
  `into_one`) and keep the smaller `Each`. The checker verifies the step,
  loop invariant, and symbolic `separate`/`remainder` equations without
  enumerating runtime cardinality or runtime holes, while total compile-time
  checking still depends on proof obligations, control-flow joins, and custody
  relationships.
