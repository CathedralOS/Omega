# Checked byte observations

[PR #3746](https://github.com/CathedralOS/Omega/pull/3746) implements the byte
observations used by Room A1. Root owns the remaining multiplication-table work
in worktree `worker-3`; the prior handoff was accepted.

## Completed customer

`samples/cli/probes/bounded_concat` copies `"Room "` at offset 0 and the live
`"A1"` label at offset 5. Label capacity 4 (live length 2) and text capacity 16
(live length 7) still pass the `"Room A1"` / length-7 check. Explicit Core
imports and Ascii/Wrapping casts preserve those bytes and bounds.

At `7a524376172b7cac2c3af55a3971ea4cb7eab037`, the optimized compiler
`e4c707d87d8acb2cc85b1c9ea39d9d0b721179546ae9d950db37af23cdc2c3a7` runs Room with
native exit 0 and Psi exit 0 in 16.83 seconds on macOS arm64. A normal package
update refreshed the compiler identity without changing source. Independent
inspection of the saved artifact exits 0; receipts live in
`build/byte-observers/saved-room-after-refresh/` with artifact SHA256
`72d0856485b1070a9159ed04594bfebff68fbae20639c35ad72ea90028c9b6f7`.

Byte predicates keep their exact declarations and call contracts through
checking and saved artifacts. ASCII implies UTF-8, not the reverse. A subslice
must prove any predicate that slicing can break. A type annotation cannot prove
its own requirement, and mutating a borrow still requires restoring the lender's
invariant.

All 12 affected crates pass Clippy (`--all-targets -D warnings`). One known
diagnostic gap remains in the byte tests: the malformed restoration test fails
to compile as expected, but claim verification turns its specific restoration
error into a generic unavailable-storage error (tracked in
`OWNER_CODE_CONCERNS.md`; the strict test assertion stays intact). Three final
proof-search tests pass, including kernel-checked certificates and rejection
without headroom.

## Remaining customer

`samples/cli/basics/multiplication_table` still needs all nine ordered 28-byte
rows from both native and Psi, plus independent artifact inspection, keeping its
Std dependency, 28 spaces, writes, arithmetic, bounds, and output oracle intact.
The migrated source aligns Utf8/Wrapping domains and explicit Wrapping removal
at plain-i32 helper calls with current rules.

The same `7a524376172` compiler gets stuck in repeated bound and case proof
search before either engine runs; we stopped the latest run after ~4 minutes.
Making case proofs lazy cut peak RAM from 18.5 GiB to 2.6 GiB, but checking
still did not finish, so this proves neither an end-to-end speedup nor table
acceptance. Logs and profiles live in
`build/byte-observers/byte-after-lazy-cases/`.

Pick up from that proof-search bottleneck: keep the original table and oracle,
fix the shared root cause, and keep every reachable proof branch and formation
obligation. Room does not close any task-board item, and no design question
blocks this work.

Governing contracts: [byte views](../../spec/terminal-psi/byte_views.md),
[domains](../../spec/language/domains.md),
[invariant windows](../../spec/language/dependent_values.md#invariant-windows),
and [structural access](../../spec/terminal-psi/structural_access.md).
