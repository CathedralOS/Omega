# Owned activations and typed replies

Ratified 2026-11-09 as documentation. Source code can hold exclusive control
over running an activation, letting libraries build generators, schedulers, and
tasks over it. The spec lives in
[task activation](../../spec/build/task_runtime.md#owned-activations-and-typed-replies).
No compiler support or test result is claimed here. Delete this note once
`OWNED-ACTIVATIONS` in [TASKS.md](../../../TASKS.md) lands.

## Context

Only the runtime could resume a parked activation; a `Task<Output>` holder could
only cancel or finish it. Pulling items from a producer with nested control flow
therefore needed a hand-written state machine or a task, mailbox, and scheduler,
with no deterministic stepping. Core iteration was callback-only. The spec
already separated stepping control, storage, and the task handle, but source
lacked access to the first.

## Decisions

1. [Storage plans](../../spec/build/task_runtime.md#storage-plans), `suspends`,
   `blocks`, and their markers keep their meanings. No `yield` keyword,
   yielding clause, or generator-colored machine.
2. Preparing an activation takes an exact entry machine, arguments, its checked
   storage plan (selecting `ActivationStorage`), and compatible backing memory.
   Preparation runs nothing and returns unused inputs on failure.
3. Stepping control is a linear handle with one owner. A running activation and
   a usable handle never coexist.
4. Stepping runs until return or park, yielding either the result with backing
   returned or the paused activation with its pending request. No built-in
   yielded outcome.
5. Stepping never parks the caller. Caller reach includes all child operations,
   preserving blocking and crashes; storage and loans stay tracked; termination
   requires proof that resuming stops. The innermost park always returns to the
   stepping owner (a compiler-recognized boundary).
6. Each park records its occurrence, live activation, outgoing request, and
   reply contract. Resuming requires both the paused activation and a matching
   reply; mismatched or stale replies return both unchanged.
7. A reply means what its park contract says. A recheck wakeup is not a
   completed operation. Early replies cannot start concurrent runs, and waits
   cannot lose readiness between checking and subscribing.
8. Payloads travel over typed protocol endpoints. Receiving yields the item and
   a one-shot handle for that send; nothing recovers types from an untyped
   pause. Schedulers hold pending work in checked callable fields under `some`.
9. A generator is a rendezvous library. `emit` is a normal suspending call; the
   consumer replies continue or stop, and stop runs producer cleanup. Paused
   activations cannot be discarded; closing may suspend.
10. `Task<Output>` stays the observation/completion handle with no stepping right. A
    task system combines stepping, a scheduler, and a completion protocol.
11. Core holds compiler-backed activation declarations and basic rendezvous and
    generator libraries; packages hold executors, pools, and host wait adapters.

## Stages

| Stage | Establishes |
| --- | --- |
| Foundation | Stepping control, typed endpoints/replies, checked pairing, preserved loans and carry, continue-or-stop shutdown. Owned or copied items. |
| Lending | Borrowing paused local storage into the consumer, exposing only the payload and blocking acknowledgment while reborrows live. |
| Contract precision | Pause-protocol contracts naming protocol and scoped endpoint (inferable from held endpoints), plus per-step progress. |

The last two stages are independent. Until contract precision lands, a manual
generator API keeps an other-pending-work outcome and general `next` may
suspend.

## Sketch

Names illustrate the planned core library.

```omega
data Announcement { first: u32; second: u32; }

machine announce(emitter: @mutable Emitter<u32>, job: Announcement) suspends {
    suspend Emitter::emit(emitter, job.first);
    suspend Emitter::emit(emitter, job.second);
}

machine drain(generator: Generator<u32>) suspends {
    transition suspend Generator::next(move generator) {
        Next::Item { value, generator } -> handle(value, move generator)
        Next::Finished -> done()
    }
    machine handle(value: u32, generator: Generator<u32>) suspends {
        use_value(value);
        drain(move generator)
    }
    machine done() {}
}
```

## Acceptance

- A copying generator and round-robin scheduler run as ordinary libraries over
  stepping in compiled and interpreted tests.
- Stale or mismatched replies return both activation and reply unchanged.
- A recheck wakeup cannot stand in for a completed read or release its buffer.
- An early reply never starts two runs of one activation.
- Stopping after ten items runs producer cleanup and returns backing memory;
  dropping a paused activation fails to compile.
- A borrowed slice and thread-restricted resource held by the producer stay
  enforced across every park.
- `Task<Output>` cannot step or resume its activation.
- Tasks rebuilt on this primitive keep their documented behavior.
