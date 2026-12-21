# Concurrency and atomic observation

Concurrency runs [ordinary machines](machines.md) on an admitted
[task runtime](../build/task_runtime.md). It introduces no async machine kind
and does not wrap results in futures. Ownership prevents ordinary shared
mutation; a shared reference crosses activations only under an approved
concurrent-access contract that preserves
[the loan and its backing](../resources/suspension.md). Copyability, exclusive
transfer, and shared mutation are independent permissions.

Pools, supervisors, bounded mailboxes, and multiplexed case-bearing events are
ordinary library data and policy. Omega has no built-in `select` or privileged
task-group construct. Physical storage, provider custody, and task-claim
ownership are tracked independently.

## WorkerPool scoped slice dispatch

A `WorkerPool` scoped dispatch may lend shared read-only input slices
(`@[Element]`) and exclusive mutable output shards (`@mutable [Element]`) to
resident workers. The dispatch checks that all output shards are in bounds and
pairwise disjoint before issuing any shard. Ordinary loan rules also exclude
overlap between an output shard and any shared input. Dispatch lends views of
the caller's storage and reuses the pool's workers.

Each callback receives the shared inputs and its own output shard for that
invocation. The worker relinquishes those loans on completion. Neither the
callback nor the worker may retain access past completion, including through a
stored view or a delegated activation. The caller keeps the backing live and
respects the outstanding loans until the scope recovers them.

The scope returns only after observing completion of every issued shard and
recovering every loan. The [task runtime](../build/task_runtime.md#workerpool-dispatch-completion)
defines the completion barrier. Psi and one-worker execution invoke the same
shard callbacks sequentially in shard-index order.

## Atomic operations

Atomics are dedicated core storage cells, not ordinary integers made implicitly
atomic. `Atomic<Value>` parameterizes an atomic cell by its resident value type `Value`,
which must have an admitted hardware atomic scalar carrier (`bool8`, `i8`, `i16`,
`i32`, `i64`, `u8`, `u16`, `u32`, `u64`, or unqualified `u128`). Carriers up to
64 bits may be qualified by a domain (`Value in Domain`, such as
`Atomic<u32 in AtMost<100>>`). `AtomicBool`,
`AtomicI8`–`AtomicI64`, and `AtomicU8`–`AtomicU64` are unqualified shorthands
for `Atomic<bool8>`, `Atomic<i8>`–`Atomic<i64>`, and `Atomic<u8>`–`Atomic<u64>`.
Non-hardware integer widths (such as `u23` or `u69`), aggregates, and other
non-atomic types reject: arithmetic capability never creates hardware support,
and Omega never widens a carrier or inserts hidden software locks.

`AtomicU128` is shorthand for `Atomic<u128>`, the dedicated compare-and-exchange
carrier for an unqualified `u128` resident. It occupies 16 bytes and requires 16-byte alignment wherever it
is stored, including as a field or an array element.
`compare_exchange_u128` compares all 128 resident bits with the expected value
in one event. On success it replaces all 128 bits indivisibly and returns
`Exchanged`. On mismatch it leaves the resident unchanged and returns
`Mismatched` with the value observed by that event. The library wrapper uses
`GlobalOrder` for both success and failure. The carrier admits only decisive
compare-and-exchange.

Native execution requires a lock-free realization. On x86-64 this uses
`lock cmpxchg16b` on a deployment that supports it. On AArch64 this uses
`casp` with the required ordering or an `ldaxp`/`stlxp` retry sequence. A native
target without an admitted realization rejects the operation. Psi executes the
full-width comparison and conditional replacement as one sequential step.

Standing invariants over an atomic cell's resident value belong on `Value`'s domain,
never on an enclosing `data` declaration's `requires` clause:

- Zero-initialization and construction must prove the initial value satisfies
  `Value`'s domain.
- `load` returns `Value` (preserving its domain); `store`, `swap`, and
  `compare_exchange` take `Value` and return displaced or prior values in `Value`.
- Read-modify-write `fetch_*` operations are permitted on `Atomic<Value>` only when
  the operation proves the resulting value stays in `Value`'s domain for every
  possible prior value in `Value` (for example, `fetch_and(mask)` preserves
  `AtMost<100>`, while an unbounded `fetch_add` on `AtMost<100>` rejects in
  favor of a checked `compare_exchange` loop).
- Borrowing an atomic field yields `@Atomic<Value>`, preserving `Value`'s domain so no
  callee can bypass the standing bound through an unconstrained `@AtomicU32`.

Generic code uses one sealed core requirement per primitive operation, shared by
ordinary atomics and admitted accessors:

| Requirement | Result |
| --- | --- |
| `AtomicLoad<Value>` | Observed value. |
| `AtomicStore<Value>` | No value. |
| `AtomicSwap<Value>` | Displaced value. |
| `AtomicCompareExchange<Value>` / `AtomicCompareExchangeOnce<Value>` | Observing decisive / single-attempt outcome. |
| `AtomicTryExchange<Value, Key>` / `AtomicTryExchangeOnce<Value, Key>` | Non-observing decisive / single-attempt outcome. |
| `AtomicFetchAdd<Value>` and individual fetch requirements | Instruction-observed prior value. |

[Access policies](../resources/access.md#atomic-compare-exchange-outcomes) define
the exact outcome types, canonical cases, resident-custody rules, and
per-operation conformances. The explicit parameter accessing atomic storage is
shared. Fixed representation, admitted width and alignment, total decode/encode,
and round-trip laws are required for every operation; arithmetic capability never
creates hardware support. Exact-forwarding wrappers may derive conformance
mechanically; other implementations require checked proof or admitted evidence.

Representation
[recasts preserve access authority](../layouts/recasts.md#access-authority-and-concurrent-observation).
An atomic store's shared parameter still carries mutation permission, and casting
an ordinary shared reference cannot fabricate it. Conversely, an atomic shared
view cannot become an ordinary read view without the exclusion required for
non-atomic reads. True exclusive access permits representation-compatible recasts
that preserve validity and custody. Atomic-to-atomic views keep their operation
and observation rules. None of this establishes a mutex's payload-custody
protocol.

[Domain access policy](domains.md#domain-owned-read-and-write-authority) governs
atomic events too: observation requires the read grant, mutation requires the
write grant, and read-modify-write requires both. Shared atomic access does not
exempt code from a domain's writer list; authorized machines may lend that access
to an atomic helper without making the helper a new establishment route. Policy
and custody survive representation casts. None of these grants proves that a
mutex holds exclusive access to a separate payload.

Observing compare-exchange compares stored bits against `encode(expected)`, not
user equality. Non-observing exchange uses the chosen copyable key's encoding
law. Fetch proofs must cover every raw representation the provider can read,
authorize the exact transition and operand encoding, and link the decoded output
to the logical operation. External reads and writes never synthesize a fetch or
exchange.

Fetch and swap return the prior value observed by the atomic instruction or its
successful retry, never by a separate racing load. A successful compare-exchange
does not duplicate the expected value. Constructing or zero-initializing an
outcome proves no atomic event; only the checked operation contract does. The
zero outcome tag means mismatch, not success; if its payload is not zero-valid,
the outcome stays unusable until established. Pre-execution storage can wrap it
in an ordinary `Empty | Ready(outcome)` sum rather than changing the operation's
cases.

## Orderings

Ordering is explicit proof-static operation data, not a runtime choice. Load,
store, swap, and fetch take one ordering; compare-exchange takes separate success
and failure orderings.

| Ordering | Required meaning |
| --- | --- |
| `NoOrdering` | No cross-operation ordering beyond the atomic access and per-location modification order. |
| `Receive` | When a matching publication is observed, subsequent operations may rely on what preceded it. |
| `Publish` | Preceding operations are ordered before publication. |
| `ReceivePublish` | Receive through the read and publish through the write of one RMW. |
| `GlobalOrder` | Participate in the global order shared by all global-order atomic operations. |

Loads allow `NoOrdering | Receive | GlobalOrder`; stores allow
`NoOrdering | Publish | GlobalOrder`; RMW success allows all five. Failure
ordering is read-only: it cannot publish and cannot exceed the success ordering.
Code may prove these rules by concrete case analysis or carry them through
generic `requires`/`ensures`; naming a condition does not prove it. Conventional
relaxed/acquire/release/acquire-release/sequentially-consistent names are
reference terms only, not source spellings.

Decisive compare-exchange returns exchanged or mismatch. Its implementation may
retry failed load-linked/store-conditional attempts while keeping target-relative
work attribution. Single-attempt operations can also return `Uncommitted`,
meaning comparison matched without committing, without claiming another
participant interfered. Both failure cases use the failure ordering; success uses
the RMW ordering. One source operation does not hide unbounded target retries
from resource analysis.

`Receive` defaults to the strong release-consistency baseline. A target may pick
a weaker processor-consistent acquire only when a protocol proof covers every
added execution and preserves all published facts. Unspecialized shared code
keeps the baseline unless its complete composition is proved.

## Fences and participants

`Atomic::fence` takes a dedicated `FenceOrdering` of
`Receive | Publish | ReceivePublish`. It emits a normalized language event even
when a target needs no machine instruction. A fence alone publishes no memory;
synchronization still needs a matching atomic observation.

A publication—a `Publish`, `ReceivePublish`, or `GlobalOrder` store or
read-modify-write, or a `Publish` / `ReceivePublish` fence followed by a
`NoOrdering` store—heads a **publication sequence** on that atomic location. The
sequence consists of that heading write followed by any maximal contiguous chain
of successful atomic read-modify-write operations (`fetch_*`, `swap`,
`compare_exchange`, or `try_exchange`, of any ordering including `NoOrdering`)
on the same location, where each read-modify-write reads from the immediately
preceding write in the sequence. A `Receive`, `ReceivePublish`, or
`GlobalOrder` load or read-modify-write—or a `NoOrdering` load followed by a
`Receive` / `ReceivePublish` fence—that reads from any write in that publication
sequence `synchronizes_with` the heading publication (or publication fence),
establishing `happens_before` for all operations sequenced before it. A separate
plain `NoOrdering` store by any participant does not extend the publication
sequence and breaks it: a `Receive` reading from that store does not synchronize
with the earlier publication.

The memory model keeps the relation names `sequenced_before`, `reads_from`,
`modification_order`, `synchronizes_with`, `happens_before`, and
`global_sequential_order`. Scheduler migration may affect realization but never
creates source-visible synchronization. Portable atomics range over coherent
atomic memory, not a target-selected semantic scope.

Checked ISA barriers, device/cache/DMA visibility, and asynchronous same-context
ordering involve different participants and contracts.
[Device protocols](../resources/device_access.md) govern scoped
publication/acquisition and custody release. `Atomic::interruption_fence` orders
ordinary code against an asynchronous handler on the same execution context, not
cross-core or device observation; it requires exact installed-root evidence under
[external-root admission](../build/external_roots.md#interruption-ordering).

These rules define the required source guarantees; instruction selection alone is
not the formal memory model.

## Protocol proofs

Atomic-event analysis checks legal observations and reorderings. Transition
analysis checks concurrently running machine graphs and their exact resources—
completion, locks, queues, barriers, waits, and external events—linked by
waits-for, owns, releases, and unblocks edges. Neither replaces ordinary
ownership, initialization, or conservation.

Protocol packages may also require publication validity, linearizability, or FIFO
order. A legal stale observation is not an error on its own, but it must satisfy
the protocol's properties, including lost-wakeup protection.

### Default admission obligation

Synchronization checking is mandatory. A closed executable composition or
installation must prove the absence of internal synchronization deadlock under
its checked protocol contracts and explicitly admitted provider and environment
premises. Any unresolved obligation blocks admission. Diagnostics separate a
proved protocol violation from an obligation the checker could not discharge. A
library may publish symbolic resource relationships and obligations for its
consumer to prove without fixing the consumer's runtime or topology.

This guarantee covers partial deadlock: any nonempty group of waiting
participants whose dependencies close over unavailable protocol resources,
unavailable actions, or unsatisfiable protocol conditions, taking admitted
enabling actions into account. Unrelated runnable work elsewhere does not rescue
a deadlocked group. Conversely, a runnable activation that lacks a termination
promise is not evidence of synchronization deadlock. Spins and retries that wait
on another participant's progress count as waits even without `block` or
`suspend`. The checker distinguishes alternative enabling actions from jointly
required ones; a cycle in a flattened may-depend graph does not by itself prove a
reachable deadlock.

This check does not prove starvation freedom, livelock freedom, termination of
every activation, an external peer's eventual response, or a response deadline.
Scheduler starvation is separate from a synchronization state with no permitted
way forward. External waits must have an exact modeled or admitted boundary: an
idle server may wait for external input, but crossing a package boundary never
turns an internal worker or channel dependency into an external assumption.

### Retained protocol contracts

Checked operations record their synchronization behavior in ordinary semantic
representations and published contracts. Forwarding calls and wrappers substitute
and preserve it. Retained relationships track:

| Relationship | Required information |
| --- | --- |
| Resource subjects | Exact or symbolic identities, possible aliases, modes, lifetimes, and instance relationships. |
| Protocol transitions | Acquisition, release, enqueue, park, spin, wake, completion, and closure, with ordering and atomicity. |
| Retention | Guards, capacity permits, worker slots, execution backing, and context exclusions held through a wait. |
| Enabling behavior | Actions, participants, and state transitions that can end a wait, distinguishing alternatives from joint requirements. |
| Outcomes | Success, failure, cancellation, timeout, owner death, and execution-domain termination, with custody effects. |
| Premises | Exact selected provider, scheduling, placement, and external-event assumptions and their provenance. |

This is semantic contract data, not a new source keyword or a graph-shaped
`reaches` row. `blocks`, `suspends`, and synchronous `invokes` keep their
ordinary meanings; none replaces protocol relationships. Existing ownership,
loan, and installed-context identities supply the subjects instead of a second
name-based resource analysis.

A checked synchronization implementation links itself to its protocol through
checked operations and proof rules; custom atomic protocols carry the same
obligation. A type or machine's name never grants acquire, release, or wake
semantics. An opaque provider publishes a protocol contract whose implementation
link is checked or admitted at the foreign/provider boundary. Missing behavior is
unknown, never an empty summary; neither a caller assertion nor a model-file
digest creates a contract. The same holds for runtime callables whose bodies are
unavailable. Omitting `blocks` or `suspends` neither supplies a missing
synchronization contract nor proves that a callable cannot wait via an atomic
protocol.

Externally visible changes to waiting, acquisition, retention, ordering, or
outcomes alter the published synchronization contract and trigger ordinary
compatibility checks. A may-wait summary never promises eventual release.
Positive progress relies on authored or inherited protocol and
[termination contracts](termination.md#published-guarantees-and-private-witnesses),
or exact local evidence where those rules allow it. Termination's omission rule
is unchanged, and private witnesses stay private.

Conditional progress premises cannot bootstrap themselves across calls or package
boundaries. "A completes provided B completes" paired with "B completes provided
A completes" proves no completion, release, or wakeup. Mutually dependent
premises need a checked joint argument covering initial state, enabling actions,
and every relied-on progress step. A cyclic protocol topology can still satisfy
that argument—for example, via an initial message and checked request/reply
ordering—so a blanket ban on cyclic topologies is too coarse. Ordinary
synchronous-call and termination rules still apply.

### Linear synchronization primitives and the Token-Wait DAG

Blocking synchronization in terminating Omega code is expressed through five
sealed linear primitive families in `omega::core` (plus concurrent `spawn` over
the typed task-runtime boundary):

| Primitive | Creation | Mandatory linear consumption | Waiting operation |
| --- | --- | --- | --- |
| Exclusive lock | `acquire(lock) -> Guard<T>` | `release(guard)` | `acquire(lock)` |
| One-shot obligation | `oneshot() -> (Obligation<T>, Await<T>)` | `fulfill(obligation, value)` | `wait(awaiter) -> T` |
| Bounded stream channel | `channel() -> (ChannelSender<T>, ChannelReceiver<T>)` | `close(sender)` and `close_receiver(receiver) -> ReceiverCloseOutcome<T>` | `send(sender, value) -> SendOutcome<T>` and `receive(receiver) -> Delivery<T>` |
| Finite capacity permit | `acquire_permit(pool) -> Permit<Pool>` | `release_permit(permit)` | `acquire_permit(pool)` |
| Interrupt exclusion | `save_and_mask() -> InterruptMaskGuard` | `restore(guard)` | *(excludes preemption; required to acquire IRQ-shared locks)* |

Both endpoints of a bounded stream channel are linear and conserve every
in-flight element:

- `send(sender, value) -> SendOutcome<T>` returns `Sent` once `value` is placed
  into the channel, or `Closed(value)` if the receiver has closed—never losing
  ownership of a linear `T`.
- `receive(receiver) -> Delivery<T>` returns `Item(value)` or `Closed` once
  the sender has closed and no buffered item remains.
- `close_receiver(receiver) -> ReceiverCloseOutcome<T>` marks the channel
  receiver-closed, wakes any waiting sender, and returns either `Empty` or
  `Drained(value)` if an element was already buffered—so closing a receiver
  never silently discards a buffered linear `T`.
- Every `T` passed to `send` transfers to exactly one owner (`Delivery::Item`,
  `ReceiverCloseOutcome::Drained`, or `SendOutcome::Closed`). Non-blocking
  `try_send` and `try_receive` expose immediate capacity checks without
  requiring `blocks?`.

Ordinary Omega linearity and module encapsulation enforce that every `Guard`,
`Obligation`, `ChannelSender`, `ChannelReceiver`, `Permit`, and
`InterruptMaskGuard` is consumed along every normal return path. Four small
compiler rules complete deadlock freedom without inventing a new source keyword
or a new `reaches` primitive:

1. **No crashing while holding a token.** A scope holding a live `Guard`,
   `Obligation`, `ChannelSender`, `ChannelReceiver`, `Permit`, or
   `InterruptMaskGuard` must omit `crashes?`, unless the trap aborts the entire
   owning process or execution domain. Omega does not rely on poisoned locks.
2. **No `terminates?` back-edge while holding a token.** Bounded
   `terminates by` recursion holding a live token is valid; carrying an
   unconsumed token across a `terminates?` back-edge is rejected.
3. **No escaping tokens, and blocking discipline.** Linear sync tokens cannot
   be stored into shared containers or passed across foreign FFI boundaries.
   Holding `InterruptMaskGuard` forbids all `blocks?` and `suspends?` calls.
   Holding `Guard` permits external `blocks?` / `suspends?` I/O (such as
   `write` to a locked file descriptor, because foreign calls cannot receive
   Omega sync tokens and any Omega callback passed to foreign code is checked
   by its own contract), while internal Omega waits (`acquire`, `wait`, `send`,
   `receive`, `acquire_permit`) while holding a `Guard` are checked directly by
   the Token-Wait DAG. Internal cooperative activation parking
   (`activation::park`, `park_shared`, `park_mutable`) returns control directly
   to Omega scheduler code and is forbidden while holding any live
   synchronization token. Holding `Obligation`, `ChannelSender`,
   `ChannelReceiver`, or `Permit` likewise permits external `blocks?` I/O while
   checking internal Omega waits in the Token-Wait DAG.
4. **Unified capacity-aware Token-Wait DAG.** Whenever a participant holds a
   live token `X` at a point where it may wait on `Y`, the checker records a
   directed edge `X -> Y` using `may_overlap` place identity (distinct fields
   are distinct nodes; same-array indexing such as `locks[i]` and `locks[j]`
   requires an established order such as `requires i < j` or an
   ordered-acquire helper). Bounded channels distinguish their producer and
   consumer sides (`Sender(slot)` and `Receiver(slot)`) and track a three-state
   local occupancy summary (`KnownEmpty`, `KnownFull`, `Unknown`) for a locally
   unshared single-slot channel:
   - `channel()` starts `KnownEmpty`.
   - `send` into `KnownEmpty` uses known available capacity with **no wait
     edge** and transitions to `KnownFull`; `send` into `KnownFull` or
     `Unknown` records a wait edge on `Receiver(slot)`.
   - `receive` from `KnownFull` consumes a known buffered element with **no
     wait edge** and transitions to `KnownEmpty`; `receive` from `KnownEmpty`
     or `Unknown` records a wait edge on `Sender(slot)`.
   - Escaping either endpoint to another task/alias or joining conflicting
     occupancy states degrades the local state to `Unknown`.

   Single-threaded `send(1); receive(); send(2); receive()` therefore compiles
   with no wait cycle, whereas `send(1); send(2); receive()` (sending into
   `KnownFull` while holding `ChannelReceiver`) and cross-thread lock/channel
   backpressure cycles form cycles in the Token-Wait DAG and reject statically.
   The closed composition is admitted iff the resulting graph is acyclic.

#### Synchronization-proved termination

All five public waiting operations (`acquire`, `acquire_permit`, `wait`,
`send`, `receive`) guarantee termination (omit `terminates?`) and declare only
`blocks?` alongside their build-bound synchronization progress premise. A
terminating caller using these primitives therefore pays only `blocks?` and
retains full termination checking on all of its own loops—preventing lock or
channel usage from infecting callers with `terminates?`.

This is a **checked termination proof rule**, not an exemption from proving
termination. The primitive implementations remain in checked Omega inside
`omega::core` rather than moving behind untrusted foreign mutexes. Inside those
sealed core synchronization primitives only, a cyclic retry back-edge
establishes the default termination guarantee without a local decreasing
integer measure iff **all four** obligations hold:

1. **Restricted retry structure:** Every retry back-edge in the sealed core
   primitive is either:
   - a **parked state-wait retry** that parks via `AtomicParking::wait` on the
     observed atomic state word before rechecking; or
   - a **compare-exchange contention retry** (`AtomicCompareExchangeOutcome::Mismatched`,
     such as in `acquire_permit`'s capacity update) on that same state word
     that retries only because another participant's state-modifying atomic
     step changed the observed value.

   Arbitrary unranked loops or unguarded busy-spins reject even inside
   `omega::core`.
2. **Deadlock freedom:** The closed composition passes the capacity-aware
   Token-Wait DAG acyclicity check (Rule 4).
3. **Holder local progress:** Every holder of a linear synchronization token
   (`Guard`, `Permit`, `Obligation`, `ChannelSender`, `ChannelReceiver`,
   `InterruptMaskGuard`) satisfies Rules 1–2 (proving local termination to
   token discharge with no `terminates?` back-edge or recoverable crash).
4. **Explicit synchronization acquisition progress premise:** The composition
   admits an explicit
   [opaque progress profile](termination.md#opaque-progress-profiles) on the
   selected `AtomicParking` / synchronization provider establishing
   **synchronization acquisition progress**—explicitly distinct from weak
   scheduler fairness (`WeakFair`). Weak scheduler fairness guarantees only
   that runnable activations receive CPU time; it does not prevent an unfair
   lock or CAS-retry waiter from losing acquisition races indefinitely. The
   admitted synchronization progress profile explicitly records the required
   wakeup-delivery and contention/admission commitment (such as bounded
   contention, fair/FIFO admission, or a stronger provider guarantee) in the
   build manifest for audit and composition discharge.

**Raw `Atomic<T>` discipline:** Raw `Atomic<T>` operations are for lock-free,
non-waiting access (one-shot reads, counters, unconditional fresh-load
compare-and-exchange retries, or polling inside a `terminates?` loop that holds
no live synchronization tokens). Raw atomic retry cycles outside the sealed
core primitives receive no synchronization-proved termination discharge and
still require `terminates by` or `terminates?`: a terminating machine that
wants to wait on another participant uses `Obligation`/`Await`, `Channel`,
`Lock`/`Guard`, or `Permit`.

**Foreign and OS boundaries:** Ordinary non-blocking foreign calls require no
synchronization annotation. Blocking OS I/O calls (`read`, `accept`, `sleep`)
carry their ordinary `blocks?`/`suspends?` signature; because foreign calls
cannot receive Omega synchronization tokens, no separate `build.omg` enum or
`reaches` atom is required. The three low-level OS synchronization operations
(atomic word wait, atomic word wake, and thread spawn) are bound once through
their typed boundary traits in `{omega}/system` and used internally by
`omega::core` to implement the five linear primitives above; on hosted targets
(Linux, Windows, macOS) and on Cathedral alike, the same `blocks?` and
Token-Wait DAG rules apply uniformly.

### Locks and protected computation

The checker infers strict acquisition-order constraints for potentially waiting
nested acquisitions over actual resource relationships. Holding A while waiting
for B requires A before B; the reverse constraint conflicts unless checked
protocol evidence rules out the dangerous combination. Two parameters may alias
one nonrecursive lock, while two instances of one type may be independent locks;
neither variable names nor types settle aliasing. Read/write modes, upgrades,
recursive acquisition, and queued-writer rules are part of the protocol.

While holding an ordinary exclusion `Guard`, internal Omega waits (`acquire`,
`wait`, `send`, `receive`, `acquire_permit`) are admitted only when they
introduce no cycle in the capacity-aware Token-Wait DAG; external `blocks?` or
`suspends?` I/O (which cannot touch Omega sync tokens) is permitted. Callbacks
obey the same rule via their published contracts. Protected computation must
prove local progress to release (`terminates`, with no `crashes?` except
whole-domain abort) and cannot carry a live `Guard` across a `terminates?`
back-edge.
These local rules do not force an enclosing server to terminate, and a may-wait
summary alone never supplies the eventual-release premise another operation
needs.

A non-waiting attempt or bounded sequence that finishes without another
participant's progress is not a blocking acquisition. A retry loop that depends
on another participant's progress must establish its wait relationship. Dynamic
acquisition may follow a stable order proved by construction or checked
contracts; raw addresses, names, or allocation order do not establish an order
without evidence. Checked ordered-acquisition operations and other
runtime-enforced protocols can establish the same discipline without listing
every resource instance.

### Execution contexts and reentry

No context may wait for progress from a context it blocks from running. The
checker verifies actual interrupt sources, CPU placement, priorities, nesting,
and preemption recorded at
[external-root admission](../build/external_roots.md#admission-and-removal).
Interrupt masking used to justify lock acquisition must start before acquisition,
hold through release, and restore the prior mask. Masking one CPU never excludes
another CPU or a non-maskable source. Proved non-waiting atomic access,
partitioned ownership, and deferred work can prove safety without masking.

Synchronous reentry includes a callback acquiring a resource held by its
suspended caller, even when the callback is a different machine; an acyclic
provider call graph is not enough. Scheduling and execution-backing protocols
must likewise let every required releaser or waker run; service reach and a
declared priority ceiling alone do not prove that.

### Completion and finite capacity

Task completion, queue slots, buffer permits, worker capacity, and execution
leases all participate in synchronization checking. The checker rejects
self-waits, circular completion, and parents occupying every worker while waiting
on children that need those workers. A parent-child tree shape alone proves no
progress. Suspension releases only the resources its protocol actually releases.
Checked helping, released execution resources, or independently reserved capacity
can discharge a capacity dependency; observing current availability without a
conserved reservation cannot.

### Communication and wakeup

A sender's existence does not guarantee delivery. Checking must account for
protocol phase, initial messages, full buffers, endpoint closure, barrier
membership and arrival counts, and the actions required to enable a receive. Two
peers that both receive before sending differ from a checked request/reply
protocol. Standard protocols include one-shot completion, structured
request/reply, bounded producer/consumer, and phased barriers with explicit
membership.

An observational wait predicate must terminate, read only identified protected
state, and perform no mutation, unrelated effects, waiting, suspension, or
abnormal exit. Purity alone does not prevent lost wakeups: testing the condition,
registering a waiter, releasing protection, and notifying must form one checked
protocol. A condition wait's atomic release and reacquisition differ from an
ordinary wait that keeps the guard held. A notification to recheck proves neither
the predicate nor completion. Richer predicates can meet the same obligations
with checked evidence. The first automatic floor below promises no general
communication proof synthesis and imposes no single-Boolean-field restriction.

Cancellation or timeout counts as an enabling alternative only when the chosen
protocol provides an actionable transition and the resources to run it. A
cancellation flag alone, or a timer served only by an exhausted executor, breaks
no dependency. Finite atomic operations are distinct from unbounded retry
protocols. Atomic ordering alone proves neither eventual observation of a
published write nor eventual wakeup; protocol evidence must cover both permitted
memory observations and any progress premises it relies on.

### Initialization and terminal outcomes

A task, handler, or callback becomes externally callable only after its required
state and resources are established. Initialization waits, publication, drain,
teardown, and replacement undergo the same dependency checks. Waiting for a
handler to drain while holding a lock that handler needs fails checking. Neither
global sequential initialization nor a fixed task population is required.

Automatic cleanup keeps its rule that it must return normally without blocking,
suspending, or failing abnormally. Explicit waiting shutdown is ordinary checked
protocol code. Holding a live linear synchronization token (`Guard`,
`Obligation`, `ChannelSender`, `ChannelReceiver`, `Permit`,
`InterruptMaskGuard`) forbids recoverable `crashes?`: a trap is permitted only
when it terminates the entire owning process or execution domain under the
[survivor rules](process_exit.md#abandonment-and-survivors). Omega does not use
poisoned locks, and having a permitted crash/exit route or the power to kill a
domain does not prove that deadlock cannot happen first.

### Composition, evidence and checking cost

The checker resolves symbolic subjects and obligations against the selected
executable or installed closure, including actual providers, capacities, and
context relations. Unused eligible providers add no dependencies. Replacing a
provider or changing topology rechecks affected contracts and premises. Dynamic
tasks and resources are valid when construction and transfer preserve the
discipline; a population bound alone proves no deadlock freedom. Quantified
construction proofs and conserved reservations can cover dynamic families.

Implementation properties travel with conformances. Protocol refinement must
preserve the progress consumers rely on, including internal retries and
stuttering; keeping successful traces while adding new stuck states is invalid.
Reuse follows
[producer trust and admission](../terminal-psi/product.md#publication-and-separate-consumption).
Finite exploration proves behavior only within its enforced bound, complete
search, and sound link to the implementation; small instances and partial
searches are tests, not proofs for larger compositions. Runtime instrumentation
can catch mismatches, but observing no failure proves no theorem.

### First required automatic floor

The first automatic floor defines a sufficient discipline for exclusive locking.
Every conforming checker must derive and compose summaries for bodies and
wrappers in this fragment without handwritten protocol models or search hints:

| Part | First-floor condition |
| --- | --- |
| Locks | Nonrecursive exclusive locks with established resource identities and equal/distinct alias relationships. |
| Control | Finite sequences and conditionals/joins, using complete synchronization contracts for calls and already-checked iteration summaries. No unrolling or discovery of new loop summaries is required. |
| Protected computation | Local progress and outcome evidence is already established under ordinary termination and protocol rules; synchronization analysis need not invent a termination proof. |
| Context | Relevant entry/resource relationships and any interrupt or preemption exclusions are established. |

The checker substitutes actual resource subjects through calls, resolves
established aliases, and discards paths already proved unreachable. Across
remaining branches, it joins possibly held resources and acquisition constraints
by union. Each potentially waiting acquisition of B while A may be held adds
A before B; a release removes that exact subject on that outcome. The floor
discharges locking obligations when these strict constraints are acyclic,
protected progress and outcome rules hold, and context exclusions cover the
actual relationships. An acquisition-order cycle fails this sufficient check
unless extra evidence resolves it, though the cycle alone does not demonstrate a
reachable deadlock.

The domain consists of finite normalized summaries of any finite size, with no
arbitrary lock-count, path-count, or search cutoff. The limit lies on the
inference forms, not an implementation-chosen lock count or interleaving search.
Checking runs in polynomial work in the size of those summaries and their
resource/control graphs. As with
[required automatic discharge](../proofs/contracts.md#required-automatic-discharge),
this floor uses no optional search budget: valid in-fragment compositions pass
under every proof-work policy, including the default and
[`--floor-only`](../build/command_line.md#checker-conformance). Rejecting one is
a checker bug, not exhausted search. Checking is still charged as
[compiler work](../resources/logical_work.md#proof-discovery-and-evidence-checking).

Read/write upgrades, recursive locks, custom retry protocols, unresolved aliases,
and richer communication protocols fall outside this first floor. They satisfy
the same obligations via additional checked evidence or valid boundary admission.
Standard completion/capacity and communication automation may extend these
contracts; missing support rejects the composition rather than granting a
deadlock-free verdict.

The pipeline keeps compact per-body transitions and symbolic dependencies. The
automatic fragment must not require exhaustive interleaving search, all-pairs
resource tables, or enumerating dynamic instances. Derive summaries once and
compose them from published contracts. Extra proof search may accept more
programs, but exhausted search grants no permission and reports the unresolved
obligation.

### Stronger progress and response guarantees

The checker never infers external arrival rates; they require admitted provenance
or an enforcing rate limiter that derives an admitted-work bound, with its
rejection or backpressure recorded in the service contract.

Starvation freedom and bounded response also require the scheduler service,
critical-section progress and contention, arrival, and capacity premises.
Priority inheritance and priority ceilings are provider protocols, not a
universal scheduler or a response theorem on their own.

Quantitative bounds require a fixed topology, conserved creation permits,
enforced admission bounds, or a theorem quantified over dynamic structure.
Topology or provider changes revalidate affected memory, progress, and response
guarantees alongside deadlock freedom.

Multicore response and blocking guarantees select both a scheduler and a
resource-sharing protocol. A single-core priority-ceiling theorem proves no
cross-core bounds. A deployment must partition resources per core, forbid
cross-core sharing, or use a proved multiprocessor protocol with its own blocking
analysis.
