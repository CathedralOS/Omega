# Chapter 18: Concurrency

A task runs an ordinary machine on its own stack. You start it, keep its
handle, and finish it to collect the result:

```omega
let task: Task<WorkResult> =
    TaskRuntime::start::<WorkResult, Job, Worker::run, ActivationStorage::Fixed>(move job);

do_other_work();

let outcome: TaskOutcome<WorkResult> = suspends? blocks? TaskLifecycle::finish(move task);
transition outcome {
    TaskOutcome::Returned { value } -> use_result(value),
    TaskOutcome::Cancelled -> handle_cancellation(),
    TaskOutcome::Failed { receipt } -> handle_provider_failure(receipt)
}
```

`Task<Value>` is `[linear]`, so dropping it is a compile error: you must finish it,
store it, or hand it to a supervisor. When starting may be refused at run time,
`TaskRuntime::try_start` returns your arguments back in a `Rejected` case. The
build chooses the runtime behind `TaskRuntime`.

## Mark calls that may wait

Omega distinguishes two ways to wait: **suspending** parks the task so its
worker thread can run other work, while **blocking** holds the worker thread.
Machine headers declare what they may do, and every call site acknowledges it
with the same keywords:

```omega
let count: u32 = Counter::read(@counter);
let event: Event = suspends? Inbox::take(@mutable inbox);
let guard: Guard = blocks? Mutex::lock(@mutable mutex);
let outcome: Outcome = suspends? blocks? Operation::finish(move operation);
```

Omission means the call never waits, `?` (`suspends?`, `blocks?`) means it may
wait, and bare `suspends` / `blocks` asserts it waits on every path. A
suspending call must stand alone as a statement, simple `let` initializer,
or terminal call. To branch on its result, bind it before the transition.
There is no `async` keyword—a suspending machine is an
ordinary machine with `suspends?` (or `suspends`) in its header.

## Borrow values across a wait

```omega
let count: u64 = suspends? Storage::read(@mutable storage, @mutable buffer);
consume(buffer, count);
```

`buffer` stays borrowed while the read is parked. For a critical section that
must not park while holding a lock or hardware resource, libraries take a
non-suspending callback (omitting `suspends?`), so any callback that could park
is rejected at compile time. See
[resources across suspension](../spec/resources/suspension.md).

## Cancel a task

```omega
data Take {
    case Cancelled;
    case Got(frame: Frame);
}

machine run_worker(worker: @mutable Worker, ring: @mutable Ring) suspends? {
    let taken: Take = suspends? Ring::take(ring);
    transition taken {
        Take::Got { frame } -> work(worker, frame),
        Take::Cancelled -> cleanup(worker)
    }
}
```

`Task::request_cancel(@task)` asks a task to stop. The worker sees cancellation
as ordinary data at its next wait and runs its own cleanup; nothing unwinds
from outside, and the requester still calls `finish`.

## Wait for several events

There is no built-in `select`: give each event source a case and wait on one
mailbox:

```omega
data Event {
    case Packet(frame: Frame);
    case Tick;
    case Shutdown;
}

machine run_server(server: @mutable Server) suspends? terminates? {
    let event: Event = suspends? Inbox::take(@mutable server.inbox);
    transition event {
        Event::Packet { frame } -> Server::handle(server, frame),
        Event::Tick -> Server::heartbeat(server),
        Event::Shutdown -> Server::drain(server)
    }
}
```

## Choose where a task's frames live

The last argument to `start` chooses how a task stores its stack without
changing the machine being run:

```text
Fixed                                  Split

task A: [ whole stack ........ ]       task A: [ kept frames ]--+
task B: [ whole stack ........ ]       task B: [ kept frames ]--+--> worker stack
task C: [ whole stack ........ ]       task C: [ kept frames ]--+    (borrowed while running)
```

`ActivationStorage::Fixed` gives each task a whole compiler-sized stack that it
keeps while parked. `ActivationStorage::Split` keeps only the frames live
across a wait and borrows worker stack while running, saving memory when many
tasks sit parked. See
[activation storage](../spec/resources/activation_storage.md).

## Step an activation yourself

A generator is a `[linear]` machine you resume one step at a time using the
same `suspends?` mechanism—there is no `yield` keyword:

```omega
machine announce(emitter: @mutable Emitter<u32>, job: Announcement) suspends? {
    suspends? Emitter::emit(emitter, job.first);
    suspends? Emitter::emit(emitter, job.second);
}

machine drain(generator: Generator<u32>) suspends? terminates? {
    let step: Next<u32> = suspends? Generator::next(move generator);
    transition step {
        Next::Item { value, generator as rest } -> suspends? consume(value, move rest),
        Next::Finished -> {}
    }

    machine consume(value: u32, rest: Generator<u32>) suspends? terminates? {
        use_value(value);
        transition { _ -> suspends? drain(move rest) }
    }
}
```

## Atomics

Atomics are dedicated core types (`AtomicU32`, etc.) with an explicit ordering:
`NoOrdering`, `Receive`, `Publish`, `ReceivePublish`, or `GlobalOrder`.

```omega
data TicketLine { next_ticket: AtomicU32; }

machine take_ticket(line: @mutable TicketLine) -> u32 {
    AtomicU32::fetch_add(@line.next_ticket, 1, NoOrdering)
}
```

See [concurrency](../spec/language/concurrency.md) before designing lock-free
protocols.

## Deadlock checking

Executables must prove their synchronization cannot internally deadlock. The
checker tracks the resources held across waits and rejects cycles such as:

- Conflicting lock orders (taking A then B in one path and B then A in another).
- A parent waiting on a child while holding the only worker thread the child needs.
- Channel peers waiting to receive before either can send, or an interrupt
  waiting on a lock held by code it preempts.

Deadlock freedom does not guarantee fairness, scheduling deadlines, or external
peer responses. See
[protocol proofs](../spec/language/concurrency.md#protocol-proofs).

## Where next

[Chapter 19](chapter_19_capabilities_effects_boundaries.md) covers capabilities
and service boundaries. Complete rules live in
[task runtime](../spec/build/task_runtime.md) and
[call-site acknowledgements](../spec/language/effects.md#call-site-acknowledgements).
