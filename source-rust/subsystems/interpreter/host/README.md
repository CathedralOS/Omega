# Hosted Terminal execution

This crate runs a canonical Terminal artifact on the Psi interpreter using
explicit runtime inputs and a host request. [host.rs](host.rs) prepares the
request and validates its bindings; [execution.rs](src/execution/execution.rs)
sets up private entry storage, installs host adapters, runs the guest, and
collects observations. Adding more work budget resumes the same instance.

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
