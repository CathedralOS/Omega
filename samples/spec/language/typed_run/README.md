# Dense runtime-count ownership

Parent: **bump allocator canary**.

Fact: **A live run retains the actual established cells and their obligations through checked custody transfers.**

The nearest existing row is [resident_backing](../../resident_backing/README.md).
That row owns one complete resident value; this row owns an ordered runtime
number of cells with their individual obligations retained opaquely. Its controls
must reject forged count/custody, invalid cell partitions and duplicate extraction,
not merely invalid byte geometry or wrong resident policy identity.

In the canonical core-memory architecture, dense runtime-count runs live in the
untrusted `omega::allocation` library (`source/library/allocation/run.omg`,
exposing `Run<T>`, `PageRun<T>`, and `RunParts<T>`) over primitive core memory
(`Region` + `Resident` + `EachAt` in
`{omega}/language/core/memory/{region,resident,each}.omg`), with zero
`Placement` parameters and zero compiler privileges.

All three scalar fields are checked; the cleanup hook must print exactly once
after the explicit `M` marker, giving `MD` plus a newline. Both engines must
exit 0. This rung does not complete the runtime-count fact.

It also splits an authorized zero-byte prefix, constructs an empty live run, and forwards that
run alongside the occupied singleton. The following machines require its zero count, zero byte
length and original base; runtime checks observe the same descriptor. The positive then consumes
the empty run with `release_empty`, checks that its returned vacant backing has the original
base and zero length, and retains the singleton's cleanup oracle. Process exit abandons the
returned backing claims; this tests empty-run release, not return to an allocator.

Both singleton paths capture the admitted backing's base and length before initialization. Their
following machines require those same coordinates from the returned storage, so a runtime
equality guard cannot substitute for the operation preserving its static contract.

Historical note: the optimized fixed-base producer at `7e13cc9e1d505` originally
rejected at import resolution when resolving the legacy `core/memory/run.omg`
path before `allocation/run.omg` and primitive `Region` + `Resident` + `EachAt`
replaced it. All four hosted targets are bound, but only actual host executions
count as evidence.

The current working implementation executes the unchanged singleton on Windows
x86-64 with native and Terminal exit 0 and output `MD\n`. Its double-drop control
rejects use after transfer. A count-changing helper cannot fabricate `EachAt::Custody`
on return, and a changed owned descriptor cannot bypass `Run<T>` invariants or
`Resident::Live<Movable>` custody. An entry-only qualification may expire;
accepting such a helper alone is not evidence that it preserved live custody.
Runtime-count transformations remain open; this singleton does not establish
their acceptance.

Remaining acceptance: all nine transport places and fact-sensitive reject twins;
ordered split/merge, relocation, failure accounting, zero-sized obligations,
contained loans/carry anchors, native slices and mutable views. Retained Terminal
evidence must carry the checked cell transformation into both engines without
per-element runtime tags, custody tables or hidden occupancy updates. No part of
that acceptance is closed by the presence of this first witness.

The ratified
[`indexed_custody`](../../../../wiki/spec/resources/indexed_custody.md#operations-and-contracts)
surface realizes ordered split/merge over `EachAt` in core memory and exposes
untrusted `|run|::split` and `|run|::merge` in `omega::allocation`
(`source/library/allocation/run.omg`). The typed-run witness must also cover
spare-tail restoration when initialization rejects, alongside linear elements,
zero-sized cleanup, contained loans and failed growth. Each split/merge must
perform constant runtime descriptor work. Existing singleton witnesses do not
establish that acceptance; geometry and count equations alone still cannot admit
a cell transfer.

Remaining witness coverage spans `RunParts<T>` in `omega::allocation`, ordered
`EachAt` split/merge custody through checking, lowering, validation,
interpretation and native realization, unused-backing accounting, and recovery of
both inputs on failure. Pin exact order and disposition with controls rejecting
invalid cuts, incompatible merges, forged or duplicate custody and invalidated
loans; repeated split during disposal must add no scan of the remaining
elements.

The parent task also retains `core/content_*`, `bump_allocator_canary`,
`uefi_os_handoff_invocation`, and `secondary_processor`/`address_translation`/
`interrupt_table` acceptance. The typed-run witness supplements those
existing backing, allocation and platform canaries.
