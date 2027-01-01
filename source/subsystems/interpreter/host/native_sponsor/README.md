# Native provider sponsor

An embedding host calls `native_sponsor.omg` with a fixed slice of compiler-published adapter plans. It passes the absolute, NUL-terminated path of a worker-aware executable to `launch`. The session owns one bounded child and one private channel. Use `home_directory` for shared backing files, `install` for admitted adapter storage, and `exchange` for worker operations. A shutdown request (tag 4) waits for normal exit. Use `release` to abandon a running session. A transport failure or worker error retires the session. If reaping fails the child remains owned for a release retry.

The caller supplies reusable packet and response slices. An install takes 65 bytes plus the export, image and storage lengths. Responses expose a range in the caller's buffer. The worker protocol limits each payload to 16 MiB. The worker verifies the image digest and decodes storage before loading code. The interpreter remains responsible for admission, target compatibility, parameter geometry, ordinal assignment and lifetime obligations.

Linux and macOS pass a private stream socket as descriptor 3. Windows starts the worker suspended, assigns it to a bounded Job Object and validates the client PID on an overlapped local named pipe. The physical test runs the Rust worker entry in the supplied Omega executable.

## Wave 5 publication contract

[The native driver](../../../compiler/psi-to-code/driver/foreign_adapters/foreign_adapters.omg) publishes a `ForeignAdapterPlan` from the admitted bridge, application commitment, export and emitted bytes. It computes the 32-byte BLAKE3 image digest once. Pass the plans directly to `for_adapters` and keep their borrowed storage live for the session.

`install` takes a compiler `Identity`. Only successful plans can match. Lookup compares both 32-byte values, all normalized locator coordinates, native target geometry, call placements, callbacks, clobbers, entry control, state, adapter frame register and ordered optional scalar types. Slices compare by content across arenas. The matched row supplies the export, image and digest. The embedding host still selects the admitted provider and initiates installation.

## Checks from the worktree root

```sh
omega run --tests source/subsystems/interpreter/host/native_sponsor/build.omg
omega run --tests source/subsystems/interpreter/host/native_worker/build.omg
omega build --build-dir target/sponsor-probe source/subsystems/interpreter/host/native_sponsor/tests/physical/build.omg
target/sponsor-probe/sponsor_probe "$PWD/target/release/omega"
```

The probe checks failed exec, raw install rejection, attachment and shutdown on one channel, malformed calls, digest rejection and use after retirement.
