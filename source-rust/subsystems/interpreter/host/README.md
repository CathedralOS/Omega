# Hosted Terminal execution

This crate runs a canonical Terminal artifact on the Psi interpreter using
explicit runtime inputs and a host request. [host.rs](host.rs) prepares the
request and validates its bindings; [execution.rs](src/execution/execution.rs)
sets up private entry storage, installs host adapters, runs the guest, and
collects observations. Adding more work budget resumes the same instance.

## Serial admission

Explicit strict-serial invocations (`execute_strict_serial`,
`execute_sliced_strict_serial`, `embedding::execute_installed_strict_serial`)
and modules carrying malformed structure (`255`: missing/unknown entry, empty
body, illegal atomic ordering) or closed-worker synchronization tags
(`170..=176`) require a closed serial installation. Ordinary hosted invocations
still check exact artifact identity and record the `psisync-v6.2` dispatch
report whenever the module and installed adapters fit the closed serial
profile; when an ordinary hosted program uses ordinary Omega features outside
the `PSISYNC-V6.2` closed-serial fragment (such as atomic fences, suspension,
bounded activation claims, native borrows, checked assembly, callbacks,
interrupts, components, or platform GUI/stdio/filesystem/sponsored native
adapters), it runs without strict serial admission and leaves
`synchronization_dispatch` empty. After installing the final provider,
[the gate](src/execution/serial.rs) checks the interpreter's module
against the exact canonical semantic bytes and consumes the instance. A
later quantum can use only that instance. Files written by
`omega run --keep` have no role in admission.

For a shared test image, the host verifies the selected test belongs
to the authorized artifact and has a free unit entry. The instance
must start at exactly that machine. The closure check follows calls
from that entry even when another test used the same bytes earlier.

The gate checks every row against the installed provider graph. It
accepts neutral computation, declarations of possible blocking, local
providers, bound descriptor adapters, built-in numeric imports and
finite timer polls and isolated process exit. A timer poll requires
zero descriptors and a nonnegative duration representable in nanoseconds.
It refuses a busy clock. Other clock operations have separate contracts
and remain unsupported by the serial check. The host contract requires
descriptor waits to be external and forbids reentry. A numeric slot must be bound to the checked arithmetic adapter
that returns a result, traps or rejects the operation. The gate refuses
conflicting classifications.
An uninstalled import is permitted only in a body outside a closed set
containing the installed entry. A shared test image may retain a host
selection for a different test. The slot must have no current demand
or binding, including a completion binding. Every other unknown row causes refusal,
including in dormant bodies. Atomic access, indirect dispatch and
component installations need further proof before they can use this
profile. Existing authorization and progress checks still apply.

The [companion proof](https://github.com/CathedralOS/omega-proofs/pull/184)
checks the Rust decision table and the abstract installation rule. The
correspondence between the engine and the projected instructions and
calls remains trusted. Raw interpreter embedding and execution of native
code are separate boundaries.

## Provider and image installation

An embedder can [load an exported operation record](src/owned_provider.rs)
from a closed Psi supplier with `OwnedPsiProvider::load` or `load_staged`,
borrow the record via `OwnedPsiProvider::get` (`PsiProviderRecord`), and retire
it with `OwnedPsiProvider::retire`. Loading checks the caller's full
requirement against the description and the host-authorized image. Projected
records, members, and running invocations borrow that installation; a failed
replacement returns staged storage intact without disturbing the current
provider. This route refuses unresolved imports and platform or resource
requirements, and never installs native code.

The portable `execute` and `execute_sliced` entries run without a native image.
The [retained-image host](retained-image/retained_image.rs) also accepts a
completed native image for programs that inspect linked code layout, checking it
against the target and canonical Psi manifest before reading root machine
descriptors. Build's test runner uses this entry for comparisons and reports
inspection failures as execution errors.

[Clock bindings](clock/bindings.rs) and [filesystem bindings](filesystem/bindings.rs)
validate the calls this host can serve. The [native worker](native-worker/native_worker.rs)
owns the OS clock calls and filesystem handles behind those bindings.

The [sponsor](native-sponsor/native_sponsor.rs) installs only completed
foreign-adapter images from stage 15 ([publisher](../../compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/src/entries/mod.rs)).
Stage 15 issues a `NativeForeignAdapterImage` after emitting a shared container
from a closed adapter object and hashing its bytes. The sponsor matches each
request's target, ABI, normalized locator, application digest, and image digest
against its roster before sending the export and bytes to the worker, which
rechecks the digest before loading. That published image type is the sponsor's
only production dependency on image emission; the worker depends on the emitter
only to build test fixtures.

The core engine lives in `psi/interpreter`, whose low-level API takes explicit
host environments. This crate layers target-aware host bindings, private entry
storage, finite input replay, buffered output, clocks, and isolated-domain exit
delegation on top, accepting the source-free inputs published for a canonical
program.
