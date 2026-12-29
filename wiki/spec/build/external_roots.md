# Installed external roots

An external root accepts calls with no Omega caller—such as program entry, interrupts, and foreign callbacks. All of them use [target slots](entry_roots.md) and keep selected plans, installed authority, and runtime liveness separate. OS table formats, publication policy, and device protocols live in consumer packages rather than compiler-owned lifecycle types.

Callback and interrupt registration records pair the owning machine with its local operation. Any admitted environment assumption naming an entry and local installation operation must resolve to one exact checked installation in that entry's selected call closure. Matching operation numbers in different machines never share authority, and ambiguity rejects.

## Admission and removal

A reclaimable inbound stub requires a registration that owns the foreign-held edge and any code or component lease it depends on. The installed-root ledger records:

- the exact entry, boundary plan, selected provider/effect/receipt, and artifact;
- normalized service reach and provider exit assurance;
- stack domains, nesting/preemption relations, and acknowledgement rules;
- independent resource ceilings, realized facts, and validation evidence; and
- liveness, installed-code occurrence, and component-version pins.

Installation consumes independently supplied publication authority, and its linear root handle borrows installed-code custody. Removal returns authority only after proving unreachability and required quiescence. A process-lifetime static callback still needs the same build-time plan and report, but needs no live replacement ledger when neither its code nor its state can be reclaimed.

Installation discharges the [default synchronization obligation](../language/concurrency.md#default-admission-obligation) for the actual entry, source, placement, priority, and preemption or nesting relations. Any exclusion used to justify a lock must hold before acquisition and cover that exact context. Removal, quiescence, and replacement also check caller-held resources and capacity—waiting for a handler while holding a resource it needs is not a safe drain.

The validated provider plan stays bound to the root's normalized identity and provider execution; execution rejects any second independently supplied plan. Drift in entry, reach, provider, resource realization, installed occurrence, or boundary commitment rejects. Compact fingerprints are report coordinates only; exact facts and strong identities stay available for replay.

## Exclusive state during an installation

An installation may lend mutable state exclusively to one designated operation
while other entries can run. Admission must prove that only that operation
and its authorized reborrows can access the exclusive region for the lifetime
of the loan. The installer may forward the loan to its destination. It must
keep the backing live and stable and cannot retain a competing access path.

Check the actual arguments and selected bodies for this installation. Follow
references, slices, captured values and provider calls transitively, including
accesses possible during preemption or reentry. A shared context may expose
disjoint storage. A path from that context to even a read-only view of the
exclusive region violates the loan. Distinct parameter names or types alone
do not establish separation. Reject an unresolved access or alias.

The installation record must retain enough evidence to replay the separation
check for the same operation, callbacks and storage. No derived loan may
escape its authorized lifetime. A refused installation must leave no
published entry or retained loan. After publication, reuse requires the end
of the exclusive loan and quiescence of every entry that could still access
the storage. A nonreturning operation keeps its live obligations.

See [interrupt work state](interrupt_obligations.md#interrupt-work-state)
for the x86 interrupt scope.

## Secondary-processor startup

Cathedral or another consumer package owns processor discovery and startup sequencing—requests, acknowledgements, retries, and cancellation—using ordinary machines and boundary providers, with no AP-specific syntax or compiler-owned boot driver. The compiler builds the entry code and verifies its calling, installation, stack, state, and lifetime contracts; hardware behavior that code cannot prove remains an explicit admitted boundary assumption.

The startup provider's contract defines its arrival regime, entry representation, placement constraints, and completion guarantees, bound to the exact installed entry, processor, resources, and invocation. Caller-supplied profile numbers never prove hardware facts. Low-memory trampolines and address-derived startup vectors belong to specific protocols, not every firmware or startup provider.

| Established outcome | Custody consequence |
| --- | --- |
| Definitely not dispatched | Return the account to pending custody so a fresh attempt can retry; no later arrival from the refused attempt may occur. |
| Possibly dispatched, arrival unconfirmed | Keep the account invoked and held (neither withdrawable nor reissuable). The outstanding carrier stays answerable by a later definitive receipt that may still mark it started; timeouts and lost acknowledgements release nothing and erase no attempt. |
| Confirmed arrival at the agreed entry | Mark the processor started and hold its dedicated stack and private state until retirement. |

Confirmation binds the exact invocation and installed entry. Either a checked consumer handshake or an admitted provider guarantee can prove it; the compiler mandates no fixed acknowledgement protocol. Merely sending a request or building an ordinary success value never confirms arrival.

Settling an unconfirmed attempt abandons it without marking it started. A settlement receipt must name the exact outstanding carrier and certify both that it cannot dispatch again (no future arrival) and that nothing runs on its dedicated stack or private state. Only then does the account leave the ledger and return full custody. Missing either premise keeps the carrier outstanding, still answerable by a later startup or settlement receipt; cancellation never requires forging a fake started record.

Retiring a started processor requires a provider quiescence receipt naming that started record; incomplete drain keeps the account held and returns the started evidence. Forgetting an unresolved attempt's identity never turns it into a fresh attempt: both completion and settlement bind the outstanding invocation, preventing delayed or replayed receipts from settling another attempt or releasing its resources.

Each processor's startup resources—a dedicated stack class and private state extent—are tracked separately so no two admitted processors share backing. An account that was never invoked may withdraw with its resources intact. Once an invocation is outstanding, withdrawal is forbidden because the attempt might still arrive, and a started account stays held until retirement. The startup ledger borrows the installed entry for its full lifetime, blocking release of that installation while any attempt under it can still exist.

## Resource columns

| Resource | Ceiling | Realization evidence |
| --- | --- | --- |
| Stack | Admitted domain provision | Composed WCSU and entry-context derivation. |
| Logical work | Logical-work provision | Maximum logical work plus IR proof or admitted-provider evidence. |
| Machine state | `StatePlan` | Actual footprint and final-code evidence. |

These three columns are independent—a calling-plan digest substitutes for none of them. Root admission composes the artifact-wide stack and nesting graph, not just individual bodies (see [entry-stack composition](../resources/entry_stacks.md)). Logical-work evidence separates reconstructed Terminal entry/segment facts from admitted opaque-provider claims, binding each to its installed occurrence; bounding the whole entry requires covering every reachable segment.

Reports record ceilings, realized facts, and validation receipts without exposing private proofs or numeric entry addresses. Maximum logical work is not WCET: it aids analysis without reserving registers, altering ABIs, or authorizing sponsor, transfer, or resume operations. See [logical work](../resources/logical_work.md) and [machine-state evidence](machine_state_evidence.md).

`StatePlan` belongs to the public boundary contract, whereas stack and work realization facts normally belong to the candidate and admission provision rather than public API identity. Any replacement contract promising no reprovisioning must publish the resource ceiling that promise requires. Matching public contracts never justify reusing stale candidate-specific resource evidence.

## Installation-bound reach

An installation-bound requirement may declare one bounded abstract row `reaches <= Bound`. Before selection, the root manifest records its exact requirement-path identity, normalized bound, and internal dependencies. Ordinary callable package and component contracts cannot carry this unresolved row.

Selection supplies the concrete operation row. Installation checks that it fits the bound, substitutes it throughout the root closure, and rejects any remaining unresolved row. Matching service sets alone never prove entry/completion or multi-operation protocol coherence—that requires exact provider execution and lineage.

Generic APIs can publish deferred static callback or member reach under [static reach dependencies](../language/effects.md#static-callback-reach-dependencies). Their selected applications must also resolve to finite rows inside the installed root closure; those dependencies never create installation slots, pick providers, or grant authority.

## Interruption ordering

Installation supplies the evidence for `Atomic::interruption_fence`. The root route identifies the handler, asynchronous source, execution context, and interrupted-code relation needed to prove same-context entry; the operation cannot assert that relation on its own, and missing root or provider evidence rejects. This fence orders compiler-visible coherent memory only—device and cross-core ordering need their own contracts.

[Component publication](component_publication.md) owns live eras and publication transactions; emitting a stub alone never creates an installed root.
