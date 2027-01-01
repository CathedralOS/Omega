# Native provider sponsor

An embedding host calls `native_sponsor.omg` with a fixed roster of compiler-published images and their immutable byte arena. It passes the absolute, NUL-terminated path of a worker-aware executable to `launch`. The session owns one bounded child and one private channel. Use `home_directory` for shared backing files, `install` for admitted adapter storage, and `exchange` for worker operations. A shutdown request (tag 4) waits for normal exit. Use `release` to abandon a running session. A transport failure or worker error retires the session. If reaping fails the child remains owned for a release retry.

The caller supplies reusable packet and response slices. An install takes 65 bytes plus the export, image and storage lengths. Responses expose a range in the caller's buffer. The worker protocol limits each payload to 16 MiB. The worker verifies the image digest and decodes storage before loading code. The interpreter remains responsible for admission, target compatibility, parameter geometry, ordinal assignment and lifetime obligations.

Linux and macOS pass a private stream socket as descriptor 3. Windows starts the worker suspended, assigns it to a bounded Job Object and validates the client PID on an overlapped local named pipe. The physical test runs the Rust worker entry in the supplied Omega executable.

## Wave 5 publication contract

The current compiler-side `ForeignAdapterPlan` lacks the complete published identity. The producer must supply the 32-byte image digest, 32-byte application identity, normalized locator, complete native target, full foreign boundary entry plan and ordered scalar parameters including absent entries. Each variable field needs a canonical, lossless representation shared by publication and the runtime request. The image row also needs the export and exact emitted contents. All ranges are half-open. Locator hashes, parameter counts and target profile numbers alone cannot establish equality.

Connect the admitted publication to `for_adapters` when the compiler supplies those fields. The package dependency alone does not route interpreted calls to a native provider.

## Checks from the worktree root

```sh
omega run --tests source/subsystems/interpreter/host/native_sponsor/build.omg
omega run --tests source/subsystems/interpreter/host/native_worker/build.omg
omega build --build-dir target/sponsor-probe source/subsystems/interpreter/host/native_sponsor/tests/physical/build.omg
target/sponsor-probe/sponsor_probe "$PWD/target/release/omega"
```

The probe checks failed exec, raw install rejection, attachment and shutdown on one channel, malformed calls, digest rejection and use after retirement.
