# Runtime-sized activation storage

A runtime-sized activation allocation claims an extent from provisioned
activation-local storage: the program states a bound at authoring time and
commits an extent within that bound at runtime. This claim is the only way to
obtain a runtime-sized region inside an activation. [Dependent
values](../language/dependent_values.md#static-indices-and-runtime-witnesses)
forbid runtime-sized value binders, and no `let` local, extent index, or
runtime witness implies one.

## The bounded claim

An admitted claim operation takes a runtime-chosen committed extent and a bound,
and returns a linear extent claim over the result. The bound is either a static
byte extent or a sub-extent of provisioned storage the activation already holds
under [extent conservation](extents.md#conservation-and-loans). The compiler
rejects any claim whose bound cannot fit into the activation's closed [stack
demand](storage.md#stack-demand-and-backing) before any storage exists; an
activation without a closed demand cannot run.

The bound enters provisioned demand like a selected local: simultaneously live
claim bounds add with alignment, and claims on mutually exclusive branches
combine by maximum, matching the storage contract's branch rule. Committed
extents never widen demand. The activation always pays the bound, whether it is
a declared reservation or an attenuated sub-extent of held provisioning.

At establishment, the runtime extent must satisfy `committed <= bound`. The
claim operation checks this as an ordinary contract check: failure produces a
checked rejection outcome, never a trap or an implicit clamp. The extent's
grant provenance names activation storage, so it needs no provider grant,
receives no external provenance, and cannot be passed back to any provider seam
as freed backing.

## Custody

The claim is linear and scoped to its activation. Because its backing is
committed activation storage, the claim cannot outlive the activation: code
cannot return it across the boundary, store it in survivor state, or transfer
it to another activation, and every live claim must release before the frame
unwinds.

Claims release in reverse establishment order: a claim cannot release while a
later-established sibling is still live. Realization replays against this stack
discipline; it is not an allocator convention.

While live, the claimed region does not move, like any other activation
resident. Materialized addresses follow the frame's stable-address roster for
the claim's full lifetime. A claim live across a suspension point joins the
suspension plan's live-claim roster with its exact storage role. Its region
belongs to the [storage plan's](../build/task_runtime.md#storage-plans)
retained backing, so the region and its contents survive suspension without
duplication. Every loan through the claim must keep its backing and remain
valid across resumption or cancellation.

Borrows over the claimed extent follow ordinary loan rules. Splitting the claim
obeys extent conservation—children cover the parent exactly and merging
requires compatible lineage—and no child may outlive the parent's activation
scope.

## Publication and replay

Each runtime-sized activation allocation publishes per site:

- its bound and activation-storage provenance (never provider backing);
- the committed-extent computation the claim evaluates;
- the required release order; and
- its live-claim rows at every suspension crossing where it is live.

The enclosing frame's committed extent, stack-probe plan, and unwind roster
cover every carried claim bound under either realization: a bound committed at
frame entry, or a lazily committed region whose claim site records its own
per-granule probe schedule. Published rows form the complete record. Replay
recomputes each committed extent, verifies that it lies within its bound and
inside the activation's committed extent, and checks site/plan bijection. A
suppressed or invented extent fails replay, and the checker rejects missing or
duplicate claim rows like missing suspension rows.
