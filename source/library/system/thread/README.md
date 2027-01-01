# Native threads

Import `{system}/thread/thread.omg` and admit `WaitWake`. The build selects
a [thread provider](platforms) for the target. The provider handles OS creation
arguments, failure reporting and joining. Callers own the scheduling policy.

## Starting a thread

Use `ThreadStart::spawn_shared::<Context, Start>(context)` with a shared
borrow, or `ThreadStart::spawn_exclusive::<Context, Start>(context)` with
an exclusive mutable borrow. The result is zero on failure. For each nonzero
handle, call `blocks? ThreadHost::join(handle)` exactly once.

Keep the context alive at a stable address until the join completes. Shared
access requires synchronization. An exclusive context belongs to the new
thread until it joins. The returned integer handle does not track this lifetime.

## Registering an entry point

1. Implement `SharedStart<Context>` or `ExclusiveStart<Context>` from
   [thread.omg](thread.omg). The host calls the selected implementation's
   `posix` or `windows` operation with the typed context.
2. Declare the [native callback](../../../../wiki/spec/build/private_callbacks.md)
   with the concrete context and the effects of the work. POSIX expects a
   pointer-sized return value on hosted 64-bit targets. Windows expects a
   32-bit return value. Keep the callback in its native parameter position.
3. Import `{system}/thread/bindings.omg` in the Build that binds the callbacks.
   Use `linux_create()`, `darwin_create()` or `windows_create()` for the target.
   The [binding helpers](bindings.omg) supply the native imports.

The repository contains two ordinary path dependencies outside the distribution.
[Worker callbacks](../../../hosted/worker-pool/start.omg) share state
across threads. [Strip callbacks](../../../hosted/strip-pool/start.omg)
borrow each slot exclusively. See the [strip package Build](../../../hosted/strip-pool/configure.omg)
for the registrations and the [compiler worker host](../../../foundation/worker-host/build.omg)
for an example of consuming a pool.

For a minimal example with no pool, see the [one-job library](../../../../source-rust/application/tests/fixtures/synchronization/positive/thread_context/job/job.omg)
and [its caller](../../../../source-rust/application/tests/fixtures/synchronization/positive/thread_context/app/main.omg).
