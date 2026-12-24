# Page-based B-tree and WAL recovery

Run the application and both local packages through the sample gate from the repository root.

```text
./target/release/xtask sample-gate --filter samples/programs/systems/btree_wal_engine --no-cache
```

The application uses no input. Success prints `btree_wal_engine checksum 776666` and exits zero.

## Storage

The btree package stores a minimum-degree-two B-tree in a fixed pool of 64 pages.
Page zero is the null link. Each page holds a leftmost child and up to three
sorted key/value records with right child links. Zero denotes a vacant key or
missing value. Borrowed page views shift records in place. Insertion splits full
pages on descent. Deletion rotates or merges before entering a minimal child,
and replaces internal records with a predecessor or successor when possible.
The bounded workload uses a monotonic allocator. Merged pages stay retired
until the pool is discarded. Allocation failure stops the workload.

The wal package appends one eight-byte frame before each mutation. Bytes in order
are magic (0xb7), zero-based sequence, action (1 for put, 2 for delete), key,
little-endian 16-bit value (zero for delete), then the two Fletcher-16 sums
over the first six bytes. A complete valid frame commits one operation.

## Crash scenarios

The writer inserts 23 permuted keys, overwrites one, deletes all 23 in a
different order, refills with odd keys, then updates, deletes and inserts.
It checks each changed key and scans keys 1 through 25 at five checkpoints.
The writer's pool goes out of scope before recovery. Each replay starts with
a fresh pool and only the log bytes within the simulated durable extent.

* With 501 durable bytes, recovery applies 62 frames and ignores the five-byte
  fragment that would insert key 2.
* With 504 bytes and a changed value byte in frame 23, recovery stops after
  23 frames even though later frames are intact.

Both cases check the exact replay count and every possible workload key
against a separate formula. The printed checksum folds the first recovered
state in key order using `(previous * 131 + value + key) % 1000003`.
