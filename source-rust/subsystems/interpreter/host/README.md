# Hosted Terminal execution

This crate runs a canonical Terminal artifact on the Psi interpreter using
explicit runtime inputs and a host request. [host.rs](host.rs) prepares the
request and validates its bindings; [execution.rs](src/execution/execution.rs)
sets up private entry storage, installs host adapters, runs the guest, and
collects observations. Adding more work budget resumes the same instance.

## Serial admission

Every hosted invocation requires a closed serial installation, including
streaming, retained images, profiling and sponsor resumes. The explicit
strict entry names are compatibility aliases. After the final binding,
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
providers, built-in numeric imports, finite timer polls/waits and isolated
process exit. Descriptor operations (fact `4`) include filesystem access,
streamed output and WASI preview1/preview2 I/O. These may wait on the
external environment. Both versions of WASI can read host stdin.
The Windows standard-stream adapter records reads and streamed writes as
descriptor operations. Its sentinel handles, private error state and
captured writes complete locally. The MSVCRT `_setmode` adapter also
completes locally because it changes only its own descriptor mode table.
Fact `11` covers captured output, invocation-owned allocation and virtual
memory, local WASI operations and `WasmMemory::grow_pages`. Fact `12`
covers a checked generated field accessor, placement with a matching
lifecycle plan, or sealed run storage. Run initialization, borrowed views
and retirement require the interpreter's byte or plain element contracts
and the same invocation's installed storage resolver. A provider, host
binding or competing supply prevents local admission. Other unbound slots retain
fact `253` and cannot occur in a live body. A timer poll
or wait requires zero descriptors and a nonnegative duration
representable in nanoseconds. It refuses a busy clock.
The v6.4 host also checks Wasm wait sites. Notify completes locally. A
wait needs unequal in-range constants on fresh storage at every site,
including every incoming call to a forwarding provider. Unknown values,
intervening writes and alternate entry paths fail this check. A matching
word cannot earn fact `11` even when another call would return immediately.

Caller-owned activation calls use fact `13`. A checked direct park
returns control to the stepping caller. The checker pairs each crossing
with its suspension site and plan and records local transfers as tag
`127`, fact `14`. Scheduled workers, nested suspension and missing
plans remain outside this profile.

Other clock operations, process
launching, and GUI/network adapters remain
unsupported by the serial check (fact `252`). Admitted in-memory command-line
readers, read-only CPU topology/QoS probes, pure local C integer/division/parsing/string-length/affine/network-address
adapters, and explicitly delegated no-reentry native sponsors earn fact `11`. The host contract requires descriptor waits to be external and
forbids reentry. A numeric slot must be bound to the checked arithmetic
adapter that returns a result, traps or rejects the operation. The gate
refuses conflicting classifications.
An uninstalled import is permitted only in a body outside a closed set
containing the installed entry. A shared test image may retain a host
selection for a different test. The slot must have no current demand
or binding, including a completion binding. Every other unknown row causes refusal,
including in dormant bodies. Only checked guest atomic accesses and closed local indirect
dispatch are eligible. The serial profile rejects component installations. Existing authorization and progress checks still apply.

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

[Clock bindings](src/execution/host_imports/clock/clock.rs) and [filesystem bindings](src/execution/host_imports/filesystem/filesystem.rs)
validate the calls this host can serve. The [native worker](native-worker/native_worker.rs)
owns the OS clock calls and filesystem handles behind those bindings.

The [sponsor](native-sponsor/native_sponsor.rs) installs only completed
foreign-adapter images from stage 15 ([publisher](../../compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/src/entries/mod.rs)).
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
