# Task activation and lifecycle

A selected `TaskRuntime` boundary provider runs an ordinary named machine as a
separate activation.
`TaskRuntime::start::<WorkResult, Job, Worker::run, ActivationStorage::Fixed>(runtime_authority, job)`
and `TaskRuntime::try_start` are path-invoked boundary requirements with no
receiver value, backed by a Build selection. The machine argument is a
compile-time machine symbol—not capture inference or a runtime function value.
Core's `TaskWorker<Arguments, Result>` takes the job and returns the result, allowing
suspension and blocking; wrappers calling their static worker publish the
[operational dependencies](../language/effects.md#static-callback-operational-dependencies)
of that call. The last static argument selects the compile-time
[storage plan](#storage-plans) for the new activation. Direct `Worker::run(job)`
stays an ordinary call. There is no bare spawn, implicit detach, future
transform, or privileged supervisor.
[Call acknowledgements](../language/effects.md#call-site-acknowledgements) cover
only what start/control operations may do to the caller.

Runtime machine values are separate; accepting them changes neither these static
entry APIs nor task authority. When needed, pass explicit callable/context data
through a statically selected trampoline under ordinary entry, lifetime, effect,
and custody contracts.

Root profiles may pick default providers and owners may override slots, but
starting or controlling a task always requires a held runtime capability—
selection never grants ambient authority.

## Runtime providers and call authority

Task runtimes are ordinary selected packages over the owned-activation boundary.
The compiler owns activation lowering, preservation, plan checking, and checked
control transfer; runtime packages own allocation, queues, scheduling, capacity,
and lifecycle bookkeeping. Core recognition of `TaskRuntime::start`/`try_start`
and a generated activation plan never prove that an executor exists or
implements those duties. Providers must not rely on private compiler frame
layouts or raw continuation addresses to invoke admitted activation ops.

`start` and `try_start` take an explicit runtime-authority value or borrow
before job arguments. Its checked qualification and provenance authorize that
runtime instance and execution context before the call—it is ordinary data, not
a provider selector or receiver. Public visibility, core imports, `reaches`, and
provider selection cannot supply that authority. Apply the same protection to
every lower-level activation or control-transfer entry, or restrict access to a
checked route under
[initial-call authority](../resources/authority.md#initial-call-authority).

Restricted issuance controls who can mint the runtime qualification, while call
preconditions and access policies control authorized use—an unrestricted domain
named Authorized is insufficient. An admitted entry may establish initial
authority under its contract, and checked code may delegate or forward it
without creating endless token chains. Selection picks code; it never mints
authority. Native/boundary admission keeps all its assumptions and
physical-authority checks.

Authority to start work is separate from available capacity. `start` must
establish required reservation/backing and custody before execution, whereas
`try_start` may decline and return unretained arguments and resources.
Qualifications never mint storage. Startup and lifecycle calls must agree on
runtime instance, activation ID, backing custody, and settlement; forged
provider/activation fields establish no real task claim, and owning `Task<Result>`
alone grants no execution custody.

The runtime also states its
[synchronization contract](../language/concurrency.md#completion-and-finite-capacity):
which worker slots, execution leases, and capacity it keeps or releases while
waiting, and how completion becomes enabled. Suspension alone never proves
release of those resources. Closed composition checks self/circular completion
and parent-wait exhaustion; helping, release, or independent reservations need
actual checked/admitted protocols, not provider names or nominal worker counts.

Root profiles may default to a shipped reference provider without requiring one
universal runtime. Configurations unable to realize demanded task behavior
reject explicitly instead of substituting a no-op. Authored providers need
checked bodies or admitted native bindings; only exact compiler primitives keep
sealed custody.

## Three owners

| Relationship | Responsibility |
| --- | --- |
| Execution custody | Unique right to run and resume the activation: a runtime under its pinned provider contract, or source holding the linear execution claim. |
| Physical storage | Accountable backing and lifetime for activation state. |
| `Task<Result>` ownership | Linear right and obligation to observe, cancel-request, transfer, or settle that activation. |

`Task<Result>` need not hold or borrow the stack; its provider/activation ID and
lifecycle authority are distinct. Arena pools, hosted providers, remote
executors, and inline runs can satisfy the same task contract with different
storage layouts. Inline completion may shorten storage lifetime or embed a
result without settling the returned linear claim.

## Activation description and stack

The compiler monomorphizes the worker machine and derives an activation
description recording its contract/entry, argument/outcome layouts, target
calling plan, selected storage plan with whole-call-graph WCSU `StackPlan<Storage>`,
canonical suspension crossings with live loans and backing, and cancellation or
operational rules required by the start call. Argument, outcome, and resident
frame types refer to the worker body's storage declarations, sized and aligned
by the program's selected target layouts. Planning produces a generated
artifact, not a representation-identical cast.

### Storage plans

An activation is an unfinished machine invocation with unique execution custody.
Suspension preserves incomplete calls, control state, live values, claims,
loans, pending ops, and cleanup obligations without returning a result or
committing a return edge. How that state is stored is a checked storage plan,
separate from suspension semantics.

Every plan provides and proves three parts:

| Part | Holds | Lifetime |
| --- | --- | --- |
| Retained backing | Everything that must survive a park | The whole activation, including while parked |
| Execution backing | Call frames and temporaries of a running segment that do not survive a park | One execution lease |
| Transition storage | Entry, saving, restoring, and switching overlap | The transition |

The plan also establishes backing lifetime and address stability. Provisioned
resources cover its capacity before execution can need it, so ordinary calls and
parks never fail with storage exhaustion under any plan. Any object whose
address must survive a park gets its retained home before its address is
exposed—relocating at park time is too late.

Callers pick the plan at activation creation with a compile-time
`ActivationStorage` argument:

```omega
machine serve(request: Request) -> Reply suspends { ... }

let fixed_task: Task<Reply> = TaskRuntime::start::<Reply, Request, serve, ActivationStorage::Fixed>(runtime_authority, move first);
let split_task: Task<Reply> = TaskRuntime::start::<Reply, Request, serve, ActivationStorage::Split>(runtime_authority, move second);
```

- The target machine never chooses: no machine declaration, `suspends` clause,
  package, or component carries a storage mode, and one machine may start under
  either plan.
- Selection is static and drives compiler lowering; providers cannot switch the
  plan of already-lowered code, and nothing reselects it at runtime.
- The plan lasts the activation's whole life: ordinary calls run within it,
  moving or resuming keeps it, and receiving executors must support it.
- Plans are not inherited; nested activations name their own plan at start.
- Wrappers starting activations for callers take `<const Storage: ActivationStorage>`
  and forward it so callers keep control.
- If the toolchain, provider, or backing cannot realize a chosen plan, build or
  admission rejects—never substituting another plan.
- Capacity is whole-program: the build sums retained demand across admitted
  activations and sizes shared execution backing for the deepest borrower,
  accounting without choosing.

#### `Fixed`

The activation receives one fixed nonmoving stack and keeps it while parked.
Retained and execution backing are the same stack, so there is no separate
execution lease and direct suspension allocates no continuation buffer. Final
frame/spill demand, alignment, entry overhead, and live call chains feed WCSU;
numeric fit alone grants no `StackLease`, and the provider must establish
backing matching the plan before running. Remote runs provision the equivalent
in their domain, and inline runs still account for stack backing. Nonmoving
frames preserve addresses for live loans and pending ops across parks, at the
cost of keeping worst-case stacks for every live activation (including parked
ones).

#### `Split`

Retained backing holds every frame and place live across a park plus every
object whose address must survive one. Execution backing is borrowed from the
execution owner for call chains finishing without parking, returning for reuse
once the running segment returns control and every surviving dependency has
ended or lives in retained backing.

Realizations may be conservative: keeping whole frames of every machine that can
park is valid, while storing only values live at parks is an allowed refinement.
Reported retained demand covers the actual chosen realization—return info,
alignment, descriptors, and transition overhead—never an estimate of live
values.

Shared execution backing counts resident executions, not workers. Synchronous
reentry, stepping a child activation, nested interrupt or external-entry
adapters, and blocking native calls each keep an execution segment live; the
plan covers full permitted nesting under
[entry-stack](../resources/entry_stacks.md#domains-and-epochs) composition
rules. A ready activation waiting for execution backing is a scheduling state,
not a call allocation failure.

Native code without a published resumption interface keeps its call state valid
by holding a fixed segment, using an accounted adapter, or rejecting the
selection—`suspends` alone never makes an opaque native frame reconstructible.
Checked Psi lowers under either plan, and separately compiled components publish
both retained and execution demand with their calling and resumption contracts.

#### Stopped states

Only source suspension may release execution backing:

| Event | Storage consequence |
| --- | --- |
| Source suspension | The plan preserves the incomplete call and its frontier. Execution backing releases once nothing surviving depends on it. |
| Interpreter budget pause | Paused interpreter state stays intact as-is, including temporaries outside source suspension points. |
| Architectural preemption | Native execution state stays resident unless a separate valid mechanism preserves it elsewhere. |

Realizations map every supported stopped state to enough retained control and
data to resume the exact same computation once: incomplete call, caller
continuations, pending request/reply IDs, whether external effects ran, and
cleanup position. An internal parked return from lowered code is not a source
return—it establishes no result, runs no return cleanup, and settles no
argument.

### Backing guarantee

The provider must guarantee usable backing for the retained part throughout the
activation (including while parked) and for the execution part while running
(under `Fixed`, the full stack throughout). Its contract states reservation and
physical-commit policy; deferred commit must keep that guarantee, and reserving
virtual addresses alone never proves sufficient backing. Hosted policies may
fault in guaranteed pages on first touch without changing the plan or bound—a
serviced fault inside the plan is an implementation detail, not an outcome. An
inaccessible guard region beyond the plan defends against false foreign
premises, never grows the stack, and follows the provider's containment policy
when hit.

Target/provider choices and physical plans live in the
[build-owned companion](../terminal-psi/product.md#build-owned-companion), not
Psi checked semantics. `05_task_activations.json` reports activation/stack
plans, canonical crossing IDs, preservation obligations, and live values/storage
at each crossing without proving provider custody, a complete WCSU theorem, or
executable task support.

Static binding records the selected runtime plan and authored `start`/`try_start`
requirement, rejecting missing or duplicate selection, requirement drift, or
narrowing of the published machine contract. Domain-separated specialization
commitments bind operation, exact requirement, package-qualified owner,
target/entry signature with parameter modes, and machine-contract commitment;
compact coordinates are reports only.

Runtime invocation receipts must join that static description, provider
plan/operation, activation plan, runtime instance, and preservation evidence.
Invocation and receipt IDs are single-use per instance; static plans are neither
receipts nor routed source establishment.

## Transactional start

`start<Storage>` returns `Task<Result>` once capacity and admission obligations are met.
`try_start<Storage>` handles dynamic capacity or environment uncertainty via
`StartOutcome<Result, Arguments>`: `Started(task)` or `Rejected(arguments, reason)`.
Known static plan/provider mismatches reject at validation or admission rather
than becoming runtime failures.

Rejection returns every moved argument and caller reservation/lease, or proves
transfer to another authorized owner—no linear value vanishes on a failed start.
Pending tasks are returned only once provider custody and compatible storage
exist. Reservations require real exclusive authority under interference:
`available >= 1` suffices only when permission blocks other starters from
spending that capacity.

## Linear task claim

`Task<Result>` is linear. `TaskLifecycle::request_cancel(@task)` keeps the claim and
requests cancellation without proving execution stopped.
`TaskLifecycle::finish(move task)` consumes it and returns `TaskOutcome<Result>`:
`Cancelled`, `Returned(value)`, or `Failed(receipt)`. Recoverable application
errors live inside `Result`; the outer sum covers lifecycle outcomes, while traps and
aborts stay declared crash routes. Generic containers keep each active payload's
substituted linear debt.

The core claim is `Task<Result> in Task::Live<Result>`, established on `start`'s owned
result and `try_start`'s `Started.task` payload. Constructing provider and
activation fields yields only an unqualified carrier. Cancellation borrows the
live claim and completion consumes it via explicit task parameters, keeping
declared suspension and blocking contracts.

Tasks may move into records, sum cases, or supervisors to transfer their
obligation. Copying, overwriting, branch loss, scope drop, and fire-and-forget
cannot discharge it, and automatic cleanup cannot join, park, fail, or settle a
task. Combined terminal stop helpers expose their own cancel/wait/failure
contracts.

Provider provenance is permission state, not an extra nominal result parameter.
Tasks backed by borrowed or partitioned storage cannot outlive it: closing a
local runtime/pool or reclaiming storage must reconcile every child claim and
lease via an owned child lease, pinning edge, or transferred reservation (none
creates a second task type).

Each admitted runtime instance owns one ledger recording each child's activation
admission and either storage owner/lease era or inline completion. Cancel
requests keep that record; settlement removes only the matching claim and
storage edge (cross-instance failures return the claim). Reuse requires a fresh
activation/lease era, never replayed evidence.

## Suspension and cancellation

[Terminal suspension](../terminal-psi/calls_and_outcomes.md#suspension) owns the
incomplete call and live frontier: parking establishes no result or cleanup
edge, and resuming continues that invocation. Parked frames are compiler-owned
and never addressable fields of `Task<Result>`; the right to resume them is the
[execution claim](#owned-activations-and-typed-replies).

Cancellation is cooperative, arriving through normal outcomes at declared
wait/safe points; requesting it never drops parked continuations or unwinds
arbitrary frames. Source runs normal control flow and cleanup as frames return,
and only terminal completion settles the external claim. Non-suspending tasks
can be finishable without being cancellable.

Architectural preemption may save opaque state at any instruction without
becoming semantic suspension or allowing migration, replacement, or
cancellation. Semantic safe points occur only at may-suspend calls or authored
scheduling ops like polls—never state transitions, backedges, ordinary calls,
allocations, or optimizer-chosen sites. Optimizations cannot insert may-suspend
polls into non-suspending kernels.

Blocking creates no safe point. Without a finite wait ceiling, blocking leaves
cancellation finalization, quiescence, and response unbounded; reports name the
blocking call/path alongside bounded surrounding code. Restricted
[logical-work analysis](../resources/logical_work.md) may certify segments to
the next safe point, while WCSU proves space, not response or wall time.
Bounded-response/termination profiles require accepted finite-wait evidence for
otherwise unbounded waits.

## Loans across suspension

Starting with a retained exclusive reference excludes conflicting parent access:
move independent work, split disjoint places, or use synchronized capabilities.
A live reference carrier alone does not authorize a loan across a park—the
crossing needs storage lifetime/pinning, aliasing, cancellation-outcome, and
address-stability evidence. Implementations may conservatively reject
unsupported loans, but blanket loan death is not the language rule.

The selected storage plan gives address-exposed storage retained homes.
Providers with CPU- or thread-local ops must satisfy
[execution-context rules](../resources/suspension.md#operations-tied-to-an-execution-context).

Cancellation conformance, inline completion, and stack reservation are separate
operation/resource facts, not fields of a universal runtime lattice. Implementing
`Task`'s cancellation request contract does not promise every task observes the
request.

## WorkerPool dispatch completion

A [scoped slice dispatch](../language/concurrency.md#workerpool-scoped-slice-dispatch)
uses the pool's resident workers for the duration of one dispatch. It publishes
the checked loans before a worker can begin its callback. A worker observes that
publication before accessing any input or output, and relinquishes its loans
before publishing completion for the issued shard. The coordinator observes
completion for every issued shard through an atomic barrier before recovering
the loans and returning. This ordering makes each shard's writes visible to the
caller after dispatch.

The barrier uses `cpu_pause()` while spinning. After bounded polling, the
coordinator may park on the batch completion word until the last worker
wakes it. The atomic publication and
observation establish synchronization. The pause instruction only supplies a
processor hint. The pool can retain its workers between dispatches while each
dispatch uses the original backing storage directly.

Psi and one-worker execution run the same shard callbacks inline in ascending
shard-index order. They end each callback's access on completion and return only
after the last issued shard completes.

## Owned activations and typed replies

Source code can hold unique execution custody over an activation as a linear
claim, letting libraries build generators, schedulers, and tasks on top.
[Storage plans](#storage-plans), `suspends`, `blocks`, and call-site markers
keep their meanings—there is no `yield` keyword, yielding clause, or
generator-colored machine.

Preparing an activation takes an entry machine and arguments, its checked
storage plan (carrying `ActivationStorage`), and compatible retained backing.
Preparation runs nothing, and failure returns every unretained argument and
resource. Retained backing stays fixed while the activation lives (including
while parked); moving the claim moves no storage. Stepping demands execution
backing via the step op's resource contract (`Fixed` reuses the retained stack;
`Split` takes it from the caller or a holding runtime). The compiler owns plan
checking and control transfer; libraries own allocation, pooling, and capacity.

Stepping a ready activation runs until it returns or parks, yielding either the
result with settled backing or custody of the suspended activation and its
pending protocol. There is no compiler-known yielded value, and running state
never coexists with a usable claim. Stepping never parks its caller. Its reach
includes child ops that may run, preserving blocking and crash routes, keeping
storage and loans accounted while parked, and requiring termination evidence
that resumption reaches a stop. The lowest-level park always yields to the
execution owner (immediate waits never invoke it)—a compiler-recognized
activation boundary, not an ordinary wrapper.

Each park point records its exact suspension occurrence, live activation with
ownership and loans, published request, and required reply contract. Resuming
pairs the suspended activation with a matching admissible reply; mismatched or
stale replies return both unchanged, and nothing turns an arbitrary value into
readiness. Replies mean only what the park contract states: a recheck notice
authorizes re-inspection, while only a completed outcome with custody evidence
proves completion. Early replies cannot start concurrent runs, and wait
protocols must subscribe before concluding pending or recheck afterward.

Payloads move through typed protocol endpoints: receiving yields the item plus a
one-shot reply capability for that publication, avoiding untyped pauses, while
schedulers drive pending packages via checked callable fields under
[`some`](../language/some_packages.md). Generators are rendezvous libraries:
`emit` suspends on a typed endpoint, the consumer replies continue or stop, and
stop runs normal producer control flow and cleanup. Suspended activations are
never discarded—protocols without stop replies must drain or transfer their
obligation, and closing may suspend. `Task<Result>` stays the separate observation
and settlement claim, granting no execution custody.

This foundation preserves loans, borrowed inputs, and backing across parks for
owned or copied items, with two independent extensions: suspension leases (which
lend paused local storage to consumers while blocking acknowledgement while
reborrows live) and pause-protocol contracts (naming the protocol and scoped
endpoint through which a machine may park, publishable or inferable from held
endpoints, enabling per-step progress). Core holds compiler-backed activation
declarations plus basic rendezvous/generator libraries; executors, pools, and
host wait adapters live in packages.

## Library and foreign providers

Arena-backed task pools are bounded reference packages, not language primitives:
provisioning sets max capacity while starts and settlements account dynamically.
Supervisors own claims, event endpoints, and policy without necessarily owning
frames. Completion can write provider-held outcomes directly without a mailbox.
Mailbox storage and endpoints may have distinct owners, and closure or task
death must keep a surviving owner for every undelivered linear payload.

A shared word/value wait plus wake-one/wake-many boundary lets libraries build
completion, locks, barriers, queues, and I/O waits where targets support it
without merging distinct host mechanisms under false guarantees. Wake need not
park; wait's suspension/blocking and
[positive progress](../language/termination.md#opaque-progress-profiles) stay
independent explicit premises.

Foreign calls either declare admitted same-stack demand (`stack BYTE_COUNT bytes`) or run
on a separately provisioned provider stack while callers account for the stub
([stack demand](../resources/storage.md), [entry stacks](../resources/entry_stacks.md)).
Callback plans/registration own inbound runs and their restricted synchronous
graph; hosted blocking executors are packages, not task-runtime modes. Guarded
native stack pools spare non-blocking workers without proving completion,
cancellation, or shutdown. Post-return storage moves into a linear protocol
claim; pre-return storage may be borrowed.
