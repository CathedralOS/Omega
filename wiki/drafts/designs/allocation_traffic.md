# Spill traffic at allocation admission

An allocation failure may lead to several rewrites before a function receives legal homes. Counting attempted spills as generated memory traffic would overstate the cost. The `allocation-research` feature observes the final selected program immediately after allocation admission, before frame lowering, encoding and the later redundant reload pass.

The [spill and scheduling study](spill_scheduling.md) follows each admitted transfer into machine code and tests what changes when the allocator chooses different victims or the program consumes results earlier.

## Reading the evidence

Use a fresh `OMEGA_ALLOCATION_DIR` per build. Within an output body, `machine` is the numeric machine identity. A compilation can admit more than one body, so use aggregate counts across repeated identities unless the build isolates a body.

* `traffic.csv` has one row per admitted function. `spill_slots` and `slot_bytes` describe distinct spill slots and the sum of their declared sizes before alignment. Multiple victims can share storage. Count functions with measured spill traffic by selecting rows where `stores + reloads > 0`. A zero here does not prove that any given function is spill-free when `unresolved_addresses` is positive.
* `stores`, `reloads` and `spill_bytes` count static accesses to spill slots. `frame_bytes` includes those transfers and all other direct frame loads and stores. The counter recognizes the allocator's adjacent zero-offset indirect sequences when the frame address definition supplies the following access's base operand. It reports unmatched spill address computations separately. Other pointer accesses, dedicated local operations, prologues and epilogues are outside this measure. Loop trips add no weight.
* `preserved_units` counts ABI-preserved units modified according to the admitted preservation plan. It does not predict how many separate saves or restores will be encoded. `copies` counts integer, floating-point and packed register copies. `coalesced` counts copies with identical assigned source and destination views. `inserted_copies` counts copies whose instruction identity was absent from the input copy set. These include copies to satisfy fixed operands and split ranges. A later pass may remove them.
* `recovery.csv` counts transformation records appended by allocation per admitted body. A record can represent a batch of victims. A fixed occurrence pass may leave a function unchanged. Splits and rematerializations have separate counts, with runtime and pressure rematerialization grouped together.

## Exact spill scheduling for one extra word

Project each block onto direct zero-offset 64-bit integer spill reads and writes. Calls, other spill accesses, spill address computations and block ends close the current window. The model treats all other operations as independent of the projected stream. A write supplies a new word. A read requires the current word. Input memory is current and every modified slot must be current again at the end.

One extra register can carry a word across requests. Each request has separate operand scratch. The objective minimizes the pair (total memory transfers, stores) lexicographically. An immediate write-through and a memory read on every demand reproduce the measured request counts and are always feasible. The model prices neither register moves nor execution latency. The extra register is hypothetical. Calls force a flush, and the model does not establish that an actual physical view can remain available between requests.

The dynamic program retains the cheapest prefix for each possible state, empty or carrying one slot clean or dirty. Equal states admit identical suffixes. A hit needs no transfer, and an overwrite replaces the previous dirty version. A miss can bypass the carry or replace it, paying to evict a dirty word in the latter case. An earlier eviction can be postponed to the first replacement or window end without increasing cost. A later overwrite of that same word can eliminate the eviction entirely. The final flush charges one store for a dirty state. This gives an exact minimum by induction over requests with linear state space in the number of distinct slots.

For example, `W7 R42 R7` needs one store and two reads under immediate write-through. Keeping 7 across the read of 42 costs one read and one final store. Replacing the carried word on every request misses that saving. The unit tests also compare all 1,024 five-request streams over two slots with an independent enumeration that permits early flushes.

`windows` counts nonempty windows. `unsupported_windows` counts windows longer than 256 requests. Only solved windows contribute to `model_stores`, `model_reloads`, `opt_stores` and `opt_reloads`. Multiply the difference in total transfers by eight for the modeled byte gap. `gaps.csv` records every strict improvement with a replayable request stream, using the spill slot's register ID after each W or R. These are opportunities in a projection. Only an independent build and execution comparison can demonstrate a saving in the final program.

Run `mbx test -p selected-instructions-to-bound-framed-machine --features allocation-research --lib traffic::` with a bounded timeout and closed stdin. The [regression fixture](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/tests/fixtures/allocation_traffic/positive/dirty_bypass/gaps.csv) uses the same format as the captured window archive.
