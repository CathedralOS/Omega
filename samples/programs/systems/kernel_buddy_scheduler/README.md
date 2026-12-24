# Kernel Buddy Allocator, Weighted Scheduler, and Ring IPC

Run `./target/release/xtask sample-gate --filter samples/programs/systems/kernel_buddy_scheduler --no-cache` from the repository root.

This sample models three cooperating OS kernel subsystems over an 8-page physical frame pool:

- **`buddy.omg`**: A 15-node binary buddy allocator covering orders 0..3 (1, 2, 4, and 8 pages) with recursive block splitting, power-of-two alignment validation, double-free rejection, and bottom-up buddy coalescing.
- **`scheduler.omg`**: A weighted fair scheduler where each quantum advances virtual runtime by `3 / weight` and retires the sender once its transfer quota completes.
- **`ipc.omg`**: A bounded 2-slot circular page-descriptor ring buffer that signals backpressure when full and drains cleanly when the sender retires.

`main.omg` verifies full split/OOM/alignment/coalesce round-trips, then pins an order-2 block while a fast sender (`weight = 3`) and slower receiver (`weight = 1`) transfer 6 order-0 pages through the IPC ring under backpressure, returning every frame to a single coalesced order-3 root block with zero leaks.

After each allocation or free, `conservation.omg` walks the tree independently.
It counts active free and allocated blocks by size, checks the free-page counter
and rejects unmerged buddies. A separate trace frees the two middle pairs of
pages. Four pages are free, but a four-page allocation must fail because the
pairs cross a buddy boundary. Releasing the outer pairs makes all eight pages
available as one block again.
