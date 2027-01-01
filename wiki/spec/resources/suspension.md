# Resources across suspension

## Processor timing state

A [timing interval](../language/secret_data.md#protection-and-restoration)
belongs to the executing context. A `suspends?` edge must account for both
continuing immediately and actually parking. On a park, complete any
protected work needed to save the continuation, then restore all intervals
owned by the departing execution in reverse order before yielding the
worker. If a callee inherited protection, the suspension path must reach
the owner or split the interval before the call. A parked continuation
retains the need for protection, never a right to restore the old worker's
state on another worker.

On resumption, save the receiving context's own state and re-establish
required protection before any dependent work, including reloads. Apply
the same rule to cancellation cleanup. Cancelling a parked continuation
without resuming it does not restore the departing worker a second time.
Reject a suspension path that cannot satisfy these rules.

## Borrows across suspension

At every call whose effective contract allows suspension, the checker checks
all live places and arguments of the incomplete call. Every loan must preserve
its referent, parent loan, access restrictions, and backing lifetime through
resumption. Parked exclusive loans still exclude conflicting access, and
cancellation or replacement must preserve or legally discharge every
outstanding obligation. These rules apply across fields, reborrows, service
calls, and terminal calls.
[Invariant windows](../language/ownership.md#borrowed-storage-invariant-windows)
keep their own crossing and restoration rules.

The selected [storage plan](../build/task_runtime.md#storage-plans) assigns a
retained home before exposing any address that must stay stable. For a
[device loan](device_access.md), the request holds backing and the exact loan
until the provider proves external access ended and the owner reacquired the
range; requesting cancellation alone releases neither. Handles may move when
moving preserves addressed storage and custody. Exclusivity alone proves
nothing about numerical addresses. Self-referential values need stable backing
before exposing internal pointers and throughout registration. None of these
rules need a general pin or in-place initialization keyword.

## Operations tied to an execution context

Providers requiring a specific CPU or host thread must establish that context
for every use and cleanup. When continuous affinity is required, the scheduler
must preserve placement across the entire interval, including preemption and
transfers. Neither an owner domain nor a linear restoration obligation proves
where restoration runs; without a checked implementation or admitted platform
boundary guaranteeing placement, the compiler rejects the operation.
Transferable handles may instead route use and cleanup to their owner.
Exclusive transfer still requires custody, and shared cross-activation access
needs a sanctioned concurrent-access contract.

When a critical section must finish before its activation parks, expose it via
an operation whose callback requirement is `suspends false`. The callback's
published ceiling covers transitive calls. Keep acquisition and restoration
inside that scope on every returning path and prevent protected access from
escaping. Blocking has its own ceiling, so providers needing both restrictions
must enforce both; preemption stays a scheduler concern.
[Interrupt mask providers](../build/interrupt_obligations.md#mask-providers-and-initial-authority)
must also establish controller authority and restore the exact previous state.

Omega has no data property or generic bound for suspension, CPU affinity,
host-thread affinity, or address stability. Multiplicity, cleanup, loans,
storage, and published operation contracts keep their ordinary meanings.
