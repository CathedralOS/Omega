# Chapter 17: Drops and cleanup

When an owned value leaves scope, Omega cleans it up. Plain data needs nothing;
a resource names the machine that releases it.

## Select automatic cleanup

```omega
data Lease [linear] dropped by end_lease {
    pool: PoolHandle;
    slot: SlotClaim;
}

machine end_lease(value: Lease) {
    let Lease { pool, slot } = move value;
    PoolHandle::give_back(move pool, move slot);
}
```

`dropped by` names an ordinary machine that takes the value by value. The
destructuring `let` takes the wrapper apart into its fields so cleanup can hand
them to consuming operations.

There is no `Drop` trait: calling `end_lease(move lease)` yourself releases the
lease early. Automatic cleanup cannot fail, wait, or crash—closing a resource
that can report an error (like a file) is an explicit call instead.

## Disposing early and taking values apart

```omega
use {omega}/language/core/types/drop.omg;

|drop|::drop(guard);                                         // run automatic cleanup now
let closed: CloseResult = blocks? File::close(move file);    // explicit fallible consumer
let outcome: TaskOutcome<WorkResult> = suspends? blocks? Task::finish(move task);
```

After any of these, the variable can no longer be used.

The package that declares a `dropped by` type can also dismantle it without
running cleanup, for example to hand back its parts:

```omega
public machine into_parts(value: Lease) -> LeaseParts {
    let Lease { pool, slot } = move value;
    LeaseParts { pool: move pool, slot: move slot }
}
```

Only the declaring package (and the selected cleanup machine) may write that
consuming pattern; outside callers use the package's public operations.

## Linear values

A `[linear]` type without `dropped by` cannot be silently dropped. Every path
must hand it to an explicit consumer such as `commit`, `finish`, or `abandon`.
Use `[linear]` when discarding a value would lose real work or leave a
transaction, reservation, or task unfinished.

## Cleanup order, branches, and crashes

- **Reverse declaration order:** record fields, array elements, and locals are
  cleaned up in reverse order (last declared, first cleaned).
- **Branches:** each branch cleans up whatever it owns that does not survive to
  the join point.
- **Partial moves:** you can move a single field out of a plain record and
  still clean up the rest; types with `dropped by` forbid partial moves.
- **Crashes skip cleanup:** crashes and process exits abandon live values
  without running cleanup ([Chapter 16](chapter_16_errors_traps_failure.md)).

## Where next

[Chapter 18](chapter_18_concurrency.md) covers tasks and concurrency. Complete
rules live in
[consumers and cleanup](../spec/language/ownership.md#consumers-and-cleanup).
