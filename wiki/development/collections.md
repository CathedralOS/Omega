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
