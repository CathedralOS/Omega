# Interning byte keys and indexing dense rows

Import `{collections}/interner.omg` and
`{collections}/dense.omg`. Use a distinct marker type
for each ID space. The inline collections have fixed capacities and reach no services.

1. Call `initialize` on an `Interner<Tag, Capacity, Bytes>` with a caller-supplied
   `u64` seed. This clears the index in O(Capacity). Reset discards all IDs
   and may reuse their numbers. It does not erase old key bytes.
2. Feed `intern` byte slices in canonical input order. On `Inserted { id }` the
   pool has copied the bytes and assigned the next zero-based ID. On
   `Found { id }` reuse the existing row. On `Full` the pool
   remains unchanged because the slot or byte limit was reached. Existing keys remain available. Use `lookup`
   for a read-only search and `resolve` to borrow the bytes for a live ID.
3. Use a `Table<Tag, Value, Capacity>` for each column of values. For
   example, `Table<Symbol, u64, 32>` and `Table<Symbol, Metadata, 32>` share
   `Id<Symbol>` when populated in the same order. Rows must support `[copy]`.
   Start with zero live rows and initialized backing, using zero initialization
   when the row type allows it. Append once per new ID. Prove spare capacity
   for `append` and a live index for `get` and `set`. Each takes worst-case
   O(1) time in the row count plus the cost of copying a value.
   Tags distinguish domains. Callers must keep IDs with their originating
   pool and avoid changing the backing fields directly.

Seeded FNV-1a with linear probing suits trusted inputs. Hashing takes time
linear in key length. A search can visit every bucket and compare key bytes
at each occupied slot. Leave spare slots to reduce clustering. The seed
provides no protection against deliberately chosen collisions.

For untrusted input, call `initialize_with_policy` with
`Policy::Keyed { k0, k1 }` and two secret, independently random 64-bit words.
This selects SipHash-2-4. The caller supplies entropy. A public replay key
does not protect against chosen collisions. Neither policy guarantees
worst-case constant-time probing or protection against adaptive attacks.

To grow or rotate keys, call `rebuild_into` with the original interner, an
empty replacement and the desired policy. It checks both storage limits
before rebuilding in ID order. Switch to the replacement
on success and retire the original before appending. Growing two copies
independently can give the same ID different meanings.

To extend a full inline table, use `extend_inline` in
`{collections}/growing.omg`. Keep the table as the
first page. The new page continues its ID sequence without copying rows.

For move-only rows, use `Page<'storage, Tag, Value>` from
`{collections}/growing.omg`. Supply a mutable slice of
`Optional<Value>` slots initialized to `None`. Start with `start` and `count`
both zero. Use `append_row` on the last page. Once it fills, call `extend` exactly
once with a fresh slice and keep both pages. The new page starts at the
next ID. Page storage can come from an arena or local arrays. The caller
acquires and releases the backing and keeps track of the pages.

For equal nonzero page sizes, divide the ID index by the page size to
select a page. For variable sizes, find the page whose live range covers
the index. Within a page, `exchange_at` swaps one slot in constant time
and returns its previous contents. Pass `None` to take ownership, then
`Some` to put the row back. Taking a row reserves its ID. Page operations
reach no services. The fixture exercises affine records without `[copy]`.

The [replay tests](../../tests/fixtures/collections/run/interner/replay.omg)
stage worker results by source position before assigning IDs. Run them with
`omega build --compare-tests tests/fixtures/collections/run/interner/build.omg`.
