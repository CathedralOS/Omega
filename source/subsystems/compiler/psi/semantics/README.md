# Psi semantics

Start with the question raised by a machine body. The [Rust module](../../../../../source-rust/subsystems/compiler/psi/semantics/src/lib.rs)
uses the same subject areas. Each Omega package registers its own tests in its local `build.omg`.
The [semantics tests](psi_semantics_test.omg) exercise integer layouts,
control flow, synchronization and the combined dataflow verifier.

| Question | Where to look |
| --- | --- |
| Can this operation run here? | [Execution](execution) covers control flow, reachability, evaluation and suspension. |
| What crosses this call? | [Invocations](invocations) checks calls, callable values, arguments and completion. |
| What can the program read or change? | [Access](access) checks permissions. [References](references) follows loans, origins and return paths. |
| Where does a view point? | [Descriptor dataflow](descriptors/dataflow) tracks contents through branches and calls. [Lifetimes](descriptors/lifetimes) tracks which backing can still be used. |
| Who owns the storage? | [Storage](storage) covers activation, borrows and affine use. [Synchronization](storage/synchronization) covers private cells, locks, waits and progress. |
| What value does an operation produce? | [Scalars](scalars) covers primitives and observations. [Structure](structural) covers aggregates, projections and content transformations. |
| Which facts justify the operation? | [Proofs](proofs) separates membership, bounded reasoning and mathematical proof checking. |
| Who supplies a service? | [Supply](supply) covers package witnesses, provider candidates and services. |

For a failure spanning several subjects, start with the corresponding
[verifier](verifiers). For encoded data start with the [wire format](../artifact/wire/README.md).
Return to the [compiler map](../../README.md) for the surrounding stages.

## Reusing machine storage

The worker owns the backing slices for each active analysis. Give nested
calls disjoint ranges and reuse the space after the call returns. All
handles and ranges are local to the current machine. Capacity failures
refuse the operation. No pass reads a prior build's scratch.

* [Calling storage](storage/activation/calling_storage/calling_storage.omg)
  checks callback backing before collecting array extents. Both walks share
  parent cursors and keep separate visit states for each type.
* [Structural qualifications](structural/declarations/structural_qualifications/structural_qualifications.omg)
  index memberships by path and domain. Follow [transfers](structural/declarations/structural_qualifications/transfers.omg)
  for successor changes and [default requirements](structural/declarations/structural_qualifications/default_requirements.omg)
  for the predicates owed when storage returns to its lender.
* [Affine frontiers](storage/plain_affine/machine_arena.omg) reset the
  region, arrival, and sparse entering cursors at machine entry. Straight-line
  bodies keep the work slice. Other bodies store and intersect only live places
  in sparse CSR entering slabs (`O(B * K_live)` instead of `O(B * P)`),
  compacting dropped regions and active homes in place and scanning only live
  active/borrowed/lent roots for `open_window_sparse`. A failed join
  invalidates the machine until the next reset.
* [Type dispositions](storage/plain_affine/permissions.omg) run sparse
  iterative post-order DFS (`O(|reachable(ty_id)|)`) into a reusable
  module-wide cache (`clear_disposition_cache` + `prepare_disposition_cached`).
* [Linear claims](storage/plain_affine/claims-and-indices/claims_state_and_bindings.omg)
  keep only live claims in sorted `(place, identity)` order with binary-searched
  per-place spans and `O(1)` empty-return checks.
* [Liveness](storage/plain_affine/liveness-transferred/plain_affine_liveness_transferred.omg)
  stores consecutive words for each block and builds predecessor ranges
  from the successor offsets. [Synchronization](storage/synchronization/linear/flow.omg)
  assigns windows as blocks become reachable.
* [Membership](proofs/membership_facts/analysis/membership_analysis.omg)
  uses the pending column of its position rows as a min-heap.
  [Descriptor frames](descriptors/dataflow/engine/engine_dispatch.omg)
  save rank and bitset cursors so a callee can return its space on pop, and
  propagate pure-passthrough steps without cloning states.
  [Residence & RPO transport](descriptors/lifetimes/transport/authority_transport.omg)
  walks occurrence predecessors, reuses the edge and queue slices for escape
  expansion, and runs two-pass RPO bitset authority transport with
  `must_seed_stamp` deduplication, pre-resolved `DeadTailStop` cutoffs,
  single-bit agreeing-join fast paths, and lazy `surviving` snapshots.
* [Dominance](execution/control-graph/dominance.omg) already reuses the
  caller's node array. It consumes child links during the tour.

Run the aggregate comparison with
`omega build --compare-tests source/subsystems/compiler/psi/semantics/build.omg`.
The aggregate test group invokes the package tests for these storage paths.
