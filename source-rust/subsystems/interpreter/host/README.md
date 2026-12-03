# Hosted Terminal execution

[host.rs](host.rs) prepares a request and admits its supplies.
[execution.rs](src/execution/execution.rs) installs the entry, runs the guest,
and collects its observations. This package runs an
already-produced canonical Terminal artifact with exact runtime provisions and
an explicit host request. It admits the requested target and bindings, sets up
private entry storage, installs host adapters and runs it on the Psi
interpreter. Replenishing work resumes the same instance.

An embedder can [load an exported operation record](src/owned_provider.rs)
from a closed Psi supplier (`OwnedPsiProvider::load` / `load_staged`), project
its borrowed record via `OwnedPsiProvider::get` (`PsiProviderRecord`), and
retire it explicitly via `OwnedPsiProvider::retire`. Loading checks the
caller's complete requirement against the description and the host-authorized
image. A projected record, projected member, and running invocation borrow that
installation; loading a failed replacement returns any staged backings intact
without disturbing the current provider. This route refuses outstanding imports
and platform or resource obligations. It does not install native code.

The portable `execute` and `execute_sliced` entries run without a native image. The [retained-image host](retained-image/retained_image.rs) also accepts the completed image for programs that observe linked code layout. It checks the supplied image against the target and the canonical Psi manifest before reading the root machine descriptors. Build’s registered test runner uses this entry for comparisons and reports inspection failures as execution errors.

[Clock bindings](clock/bindings.rs) and [filesystem bindings](filesystem/bindings.rs)
admit the calls this host can service. The [native worker](native-worker/native_worker.rs)
owns the operating-system clock calls and filesystem handles those bindings use.

The native sponsor installs only completed foreign-adapter images. Stage 15 issues
a `NativeForeignAdapterImage` after it emits a shared container from a closed
adapter object and hashes the emitted bytes. The sponsor keeps these concrete
products in its roster. It matches the requested target and ABI, normalized
locator, application commitment and image digest before passing the product's
export and bytes to the worker. The worker checks the digest again before
loading it. This publication witness is the sponsor’s production dependency on
image emission. The worker’s emitter dependency builds fixtures for its tests.
[Publisher](../../compiler/psi-to-native/pipeline/15_objects-to-image/image-emission/src/entries/mod.rs)
and [sponsor](native-sponsor/native_sponsor.rs).

The language engine lives in `psi/interpreter`. Its low-level embedding API
accepts explicit host environments. This crate supplies target-aware host
bindings, private entry storage, finite input replay, buffered output, clocks
and isolated-domain exit delegation. The public portable request accepts
the source-free execution provisions published for its canonical program.
