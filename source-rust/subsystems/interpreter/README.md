# Psi interpreter

This crate executes Terminal Psi. Start at [interpreter.rs](interpreter.rs).
Execution follows the verified
[calls and outcomes](../../../wiki/spec/terminal-psi/calls_and_outcomes.md) and
[structural ownership](../../../wiki/spec/terminal-psi/ownership.md) rules.

[Hosted execution](host/README.md#serial-admission) inspects the final
installed instance before its first instruction. The visitor resolves
providers and completion slots from that instance and uses the selected
entry for shared test images.

[CertifiedPsi](embedding/instance/certified.rs) owns an admitted raw
frame. The old `TerminalExecution` name resolves to that same type.
Every production dispatch consumes a private `CertifiedStep` borrowing
the frame, handler and component table together. An embedded instance
issues a fresh borrow after checking its entry, progress scope and
bindings. Replacing a deferred provider invalidates progress before
another borrow can be issued. A sponsor pause returns control to the
same owner. The raw instruction fixture helper exists only in unit tests.

Every low-level start and instance invocation checks the full module's
typed synchronization rows, including dormant bodies. A raw
`TerminalExecution::start_artifact` refuses imports and external completions
because each resume can receive a different handler. A `TerminalInstance`
checks progress against its selected entry and installed providers before
guest work. Binding a component checks its module and invalidates cached
progress, including during a readiness pause. The host must still supply
conforming external adapters. The hosted guarantee does not extend to
arbitrary embedder implementations.

This crate also owns the live storage ledgers under `memory/`: the
[extent ledger](memory/extents/) (`extents`),
[live access checks](memory/storage_access/) (`storage_access`), and
[layout materializer](memory/materialization/materialization.rs)
(`storage_materialization`). The host runtime reaches the first two via
`terminal_interpreter::extents` and `terminal_interpreter::storage_access`.

Three crates under `host/` and `numeric-imports/` stay separate to satisfy
`./target/release/xtask check-boundary`:

- `retained-image-runtime` is the only runtime crate allowed to read the
  completed native image (`native-artifact`); the host runtime cannot.
- `native-provider-sponsor` uses native image emission; neither the host runtime
  nor the source compiler (which depends on this crate) may depend on native
  stages.
- `interpreter-numeric-imports` pairs this crate with native
  `target-vocabulary`, isolating native code from the source compiler while
  letting native stage 00 use numeric imports without the host runtime.

Programs compile before executing here. Because this engine depends on input
representations and semantic checks rather than the compiler coordinator,
compile-time evaluation creates no dependency cycle.
[Compile-time admission and elaboration](../compiler/build/README.md) belong to
compilation, which invokes this engine and writes results back into compiler IR;
the engine refuses unchecked build-time machines. Native code generation stays
in Omega—the interpreter is never a fallback for missing native lowering (see
the [pipeline contract](../compiler/README.md)).

The interpreter installs supplied bindings and dispatches calls. Target-aware
host adapters live in Omega's host integration, reusing backend ABI libraries
and foreign-binding checks so Psi gains no Omega dependency. Ordinary Omega
provider bodies run interpreted; only external mechanisms need host adapters
([target environments and engines](../../../wiki/spec/build/embedding.md#target-environments-and-execution-engines)).

Public entry points own artifact loading and startup without verifying proofs.
External bytes decode once; in-process callers borrow a sealed Terminal artifact
view; both construct the same execution engine:

- [execution.rs](instructions/execution/execution.rs) resumes execution and
  dispatches operations; [state.rs](instructions/execution/state.rs) holds live
  state.
- [Call frames](instructions/calls/calls.rs) bind calls and save caller state.
- [Custody](memory/custody/custody.rs) checks and transfers structural ownership
  and claims.
- [primitives.rs](memory/primitives.rs) allocates local identities and tracks
  host reservations, staging its allocation cursor across record copies and
  block transitions until payloads commit.
- Reference, record, array, primitive, and byte storage live in dedicated files
  ([bytes_and_views.rs](memory/bytes_and_views.rs) and its helpers).

Each program keeps one immutable canonical module (owned or borrowed) and looks
up machines, blocks, and declarations in its sorted tables without copying trees
or executable projections. Borrowed storage must outlive all handles and paused
instances. External loading keeps the full decoded module, including
non-executable catalogs. Frames store machine and block IDs rather than cloned
graphs, borrowing operations while mutating live state through one shared owner
(not allocated per operation). Runtime payload copies, effect logs, and saved
return/cleanup metadata stay separate from code; this eliminates code copying,
not all runtime allocation, and no speedup has been measured.

The [native provider sponsor](host/native-sponsor/native_sponsor.rs) starts the
isolated worker and installs compiler-built adapter images from a caller-given
roster, matching each request's application, locator, calling convention, and
image digest before sending bytes to the worker.

An opted-in host can return a mutable view of a captured input root when that
input is the result's sole lifetime anchor and has the same referent type and
access. Native adapters match the returned address to the current invocation's
typed endpoint. The interpreter checks the live capture and restores storage
before exposing the result.

## Admission and preparation work

The
[admission contract](../../../wiki/spec/terminal-psi/product.md#publication-and-separate-consumption)
defines two routes for received code. With host trust in a specific producer
artifact, it runs via `AuthorizedTerminalArtifact`. Without it, a host can admit
it via `psi_authorization::admit_contained_interpretation` and run it via
`TerminalProgram::admit_contained`: instances require an invocation account,
bind only adapters with `serves_contained_execution` set to true, take no
components, and are rejected by native lowering. Decoding and safe Rust alone do
not isolate guests. Inspection works without execution trust under shared input
and work limits; the
[containment audit](../../../wiki/drafts/designs/psi_containment_audit.md)
reviews what is contained and audits each host binding.

`TerminalInstance::discard` terminates a faulted, stopped, or waiting guest so
it can never resume. It asks any waiting provider to cancel via
`TerminalEffectHandler::request_effect_cancellation`, reclaims the rest of the
execution, and keeps waiting buffers until the provider finishes. Subsequent
`discard` calls drain late completions via `settle_abandoned_effect` rather than
resuming and report remaining work; retained provider storage stays billed to
the invocation account. `close` succeeds only once everything finishes. An
unreapable native provider incarnation stays quarantined on its thread until a
later reap succeeds.

The [implementation plan](../../../wiki/drafts/designs/psi_claim_admission.md)
tracks the API gate, splitting inspection and preparation decoders, optional
encoded-size caps, total loading budgets, and hoisting declaration lookups out
of dispatch. An admitted program prepares lazily on first use: declared scalar
restriction memberships (`AdmittedTerminalProgram::intrinsic_memberships`),
primitive store restrictions and UTF-8 checks (`primitive_store_plan`), and
claim-bearing types (`claim_roster`). Scalar writes through reference fields
retain their containing value and check actual backing; path walks binary-search
`ProgramDeclarations` instead of scanning. Plans key on the exact declaration
view, so layout or scalar-geometry replacements prepare their own while runtime
dispatch still checks concrete value predicates and operation safety. Acceptance
measures startup and steady-state costs without assuming predicate evaluation is
cheap.

## Which execution refusals admission already covers

Execution still checks many static properties per operation: 2,087 production
calls to `malformed()` and seven `VerifiedOperationContractInvalid` refusals
(measured on `main` `47996c86b`). The tables below record which checks loading
already guarantees so future changes can move them to one-time preparation or
delete redundant ones while keeping runtime value checks in dispatch.

Programs enter execution on two routes:

- **Received** (`TerminalProgram::admit`, `retain_authorized`,
  `TerminalExecution::start_artifact`): `CanonicalTerminalArtifact::from_bytes`
  decodes bytes and marks the module received;
  `psi_authorization::authorize_terminal_artifact` authorizes the exact artifact
  and producer (`borrow` and `retain` reject received code with
  `ArtifactTrustError::ProducerTrustRequired`). `decode_closed_parts`
  (`psi/artifact/wire/src/semantic_module/semantic_module.rs`) decodes
  canonically and runs `validate_storage_foundation` and
  `validate_structural_foundation` (`foundation_validation.rs`), calling
  `machine_foundations::validate_machine` and `validate_operation_foundation` on
  every machine and operation. Decoding does **not** run the lowered-form
  checker; producer trust stands in for it.
- **In process** (`TerminalProgram::borrow`, `retain`): the local compiler
  accepted the module with the lowered-form checker, and
  `ClosedTerminalModule::new` seals it (`encode_closed_execution_module` checks
  scalar qualifications and canonical order, not the foundation validators).

"covered" below means guaranteed on both routes. Checker-only properties rely on
producer trust on the received route; untrusted execution
([admission plan](../../../wiki/drafts/designs/psi_claim_admission.md), step 5)
would expose code that assumes them, so per AGENTS.md rule 2 any removed
dispatch check must move into a preparation pass on every route, never simply be
deleted. The
[admission contract](../../../wiki/spec/terminal-psi/product.md#publication-and-separate-consumption)
requires this split: preparation computes declaration-dependent plans once, and
dispatch checks only runtime values ("actual bounds, storage liveness, access permissions, operand safety and admitted resource limits").

### The six per-operation semantic re-checks

| Site | What it checks | Already guaranteed? | Depends on run-time values? | Verdict |
| --- | --- | --- | --- | --- |
| `embedding/boundary_inputs.rs:78` `validate_access_view_referent` | Host-supplied access-view referent type, path, and qualifications exist in the module. | No (host entry input). | Yes (runs once per instantiation in `establish_access_view_inputs`). | Keep; already admission of host input. |
| `instructions/structural.rs:981` `validate_vacant_structural_local` | `EstablishStructuralLocal` names one declared storage type, holds no claims/establishments, and declares only allowed memberships. | Bytes: yes via `validate_establish_structural_local` (`foundation_validation.rs:10429`) on base catalog. In-process: checker only. Execution reads `structural_types()`, which may substitute target layouts or scalar geometry. | No (operation + catalog only). | Move to preparation against the selected catalog, then delete. |
| `instructions/structural.rs:1247` `content_transformations::validate_memberships` | `TransformContent` result memberships follow from derivations and actual source memberships. | No. | Yes (inherited memberships come from the staged value). | Keep runtime comparison; derivation-only checks can move if split later. |
| `memory/custody.rs:48` `validate_complete_claim_frontier` | Whole-value claim covers live linear claims and stored cases under one place. | No. | Yes (live claims, affine frontier, stored cases). | Keep (its claim roster is now prepared once per program). |
| `memory/custody.rs:554` `ClaimTypes::new` + `validate_owned_claim_frontier` | `ClaimTypes::new` sorts/classifies structural types on every owned argument; validator checks live claims form an exact frontier. | Base catalog: yes via `validate_intrinsic_claim_roots` (`psi/semantics/src/structural/owned_structure/owned_structure.rs`) during `validate_storage_foundation` after `StorageTypeGraph::validate_acyclic`. | `ClaimTypes::new`: no. Frontier: yes. | Done: `AdmittedTerminalProgram::claim_roster` prepares `ClaimRoster` once over `structural_types()`, read via `ClaimTypes::prepared` (including `stage_constructor_claims` in `records_and_arrays.rs`). Roster errors still fail at check sites; keep frontier check. |
| `memory/references.rs:1047` `validate_access_view_content` | View lifecycle plan matches module declarations. | Bytes: yes via `validate_access_lifecycle_plans` (`psi/semantics/src/access/access_lifecycles/access_lifecycles.rs` from `foundation_validation/foundation_validation.rs:358`). `admit_target_layouts` (`psi/execution-inputs/target-layouts/target_layouts.rs`) only filters/clones plans. In-process: checker only. | No. | Move to preparation once per plan, then delete (along with static `access_result_contract`). |

### `VerifiedOperationContractInvalid`

| Site | What it checks | Verdict |
| --- | --- | --- |
| `instructions/calls.rs:3096`, `:3122` | `CallStructural` and `CallStructuralWithScalarArguments` have a structural result. | Bytes: checked in `validate_call_structural` (`foundation_validation.rs:576`). In-process: checker only. Static; move to family 2 preparation pass, then delete. |
| `instructions/structural.rs:985` | Vacant-local re-check above. | Move to preparation. |
| `memory/custody.rs:29`, `:64` | Claim roster failure and complete-claim frontier. | Roster prepared once; keep frontier check. |
| `memory/records_and_arrays.rs:449` | Claim roster failure. | Roster prepared once. |

`VerifiedOperationContractInvalid` remains in use for the frontier check until
the other six sites move.

### `malformed()` refusal families

Counts classify the five lines preceding each call by first matching keyword to
show where work sits; each later PR confirms its sites' verdicts.

| Family (sites) | What the refusals check | Already guaranteed? | Run-time? | Verdict |
| --- | --- | --- | --- | --- |
| 1. Operation kind (37) | `operation_kind!` and `let OperationKind::X = &operation.kind else` check helper inputs. | Dispatch already matched the tag; `dispatched_operation!` (`execution.rs:2791`) uses `unreachable!`. | No. | Delete in dispatch-only helpers; mark unreachable in shared helpers. |
| 2. Result and operand kind (72) | Operation result is structural/scalar as required; scalar operand matches named type. | Partly (`validate_operation_foundation` such as `validate_establish_structural_local` on bytes; checker in-process); no general pass. | No. | Add one result-kind and operand-type preparation pass, then make execution accessors infallible. |
| 3. Declaration lookup (298) | Named machine, block, boundary machine, structural type, descriptor, domain, identity, or lifecycle plan exists. | Partly in foundation validators; no decode check resolves every terminator target block or all named declarations. | No. | Build dense ID tables at admission (rejecting missing IDs) and index them in execution. |
| 4. Frame value and place lookup (96) | Read value/place was defined earlier in the frame; call stack has expected depth. | No (checker dataflow only; decode has no pass). | Mostly no (def-before-use is static; stack depth is runtime). | Keep on bytes route until execution requires trust proof or a def-before-use preparation pass, then delete. |
| 5. Static numeric conversion (part of 6) | Operation, argument, or dispatch index fits `u32` or `usize`. | Mostly (decoders bound counts by input size, without one unified check). | No. | Move to preparation with family 2 or fold into family 3 tables. |
| 6. Run-time bounds and arithmetic (368, includes 5) | Byte offsets, lengths, extents, element indexes, and checked arithmetic on live values. | No. | Yes. | Keep (spec requires runtime bounds and operand safety). |
| 7. Live storage, claims and loans (140) | Result place free, claims/loans live, restorations match, reservations exist. | No. | Yes. | Keep (storage liveness and access permissions). |
| 8. Host and provider input (625) | Host/provider values, storage, effects, and results (`embedding/boundary_*.rs`, `memory/providers/providers.rs`, `embedding/instance/storage_observation`). | No. | Yes. | Keep (host adapters enforce their contracts; static signature checks move with family 3). |
| 9. Operand and stored type agreement (449) | Operand types match each other and result; stored cell matches named scalar type; element counts match. | Not on bytes route (checker only). | Mostly no (stored cell type is static). | Move to family 2 typing pass, keeping the few sites that compare live stored contents. |

Work order: claim roster is done; next come the two checks decoding already runs
(no new logic needed), then families 1 and 3, then the typing pass for families
2 and 9; family 4 waits on trust proof or a def-before-use pass.

## Embedding contract and probe limits

This crate exposes the public
[embedding contract](../../../wiki/spec/build/embedding.md), not just the raw
hook. `admit` runs a host-authorized artifact
(`psi_authorization::AuthorizedTerminalArtifact`), while `borrow` and `retain`
reuse in-process code and reject byte-decoded code; all share immutable code.
Before direct execution or the first invocation of an instance, the
interpreter checks private waits and screens the whole module for
unsupported synchronization. It uses the selected entry and includes
dormant bodies. A separately selected entry, such as a calling policy
embedded alongside the program it prepares, can also qualify when its
entire call closure is local. Every global check and unknown-tag refusal
still applies. The closure excludes provider calls, exits and indirect
dispatch. The default entry still requires the complete module screen.
Provider contracts remain the responsibility of the embedding host.
Inspection requires no authorization (`CanonicalTerminalArtifact::from_bytes`).
`instantiate` starts an independent instance without re-decoding via
`TerminalInstantiation` (scalar/structural inputs, optional admitted
installation, optional Terminal invocation account chosen before entry storage
allocation and shared with nested components).

[Entry storage binding](embedding/boundary_inputs/boundary_inputs.rs) populates
the entry frame. `TerminalStructuralInputs::contents` supplies complete scalar
and case contents at exact declaration paths (nested records, active case
payloads, fixed arrays, booleans, primitive widths), rejecting missing,
duplicate, inactive, or extra leaves before execution. Fixed byte arrays use
compact storage; borrowed descriptors and opaque contents are never invented;
erased fields have no runtime cell yet must be explicitly initialized; contents
grant no claims, qualifications, or reference permissions. The shared
[storage contents](memory/records_and_arrays/structural_storage/contents.rs)
walker and constructor transaction manage reservations and failure cleanup.
Complete initializers cannot overlap each other or partial inputs, and payloaded
and payloadless cases share this path.

`TerminalInstance::bind_import` binds every needed import to a checked adapter
before `invoke` runs, rejecting missing, unknown, provider-implemented,
duplicate, or mistyped bindings with no side effects. `close` frees runtime
state once settled. `TerminalImportAdapter` defines the host contract.

`TerminalProgram::defer_component` reserves a component route before entry
without supplying code or adapters (calling it early fails). `bind_component`
fills that slot while the receiver pauses at a checked host-readiness crossing
using standard import/export admission and prepared component closure. Private
code keeps its code-owner identity in both selection and plan so equal bytes
from another private owner cannot reuse either, while native consumers need a
portable identity. Work pauses and failed runs cannot authorize binding, and
bound slots cannot rebind (former test `terminal_effect_readiness` is gone).
Acquiring dependencies and preparing backing storage belong to the application
coordinator, not the interpreter.

An independent component can borrow an original closed Inert host atom under its
shared or mutable parameter contract, keeping the prepared tuple, caller frame,
home, and loan lineage live across host pauses and nested components until
normal return. Owned inputs follow normal transfer rules. Opaque identities
cannot supply materialized storage, reference companions, write-only access, or
borrowed results, and bare borrowed entry annotations supply no host storage
([component arguments](instructions/calls/component_arguments/component_arguments.rs)).

A component receiving a mutable byte slice borrows the caller's original array
cells, preserving bounds and element addresses when forwarded. Returning a sum
with a scalar payload translates its case and field declarations into the
caller's artifact (exercised together by offline Build network recording).

Lending an opaque object exposes no field cells: local scalar/atomic stores and
subtree replacements fail before creating detached payloads, while host effects
still act on the original object. Owned materialized inputs build checked
contents in the child's declaration space. Borrowed scalar records lend original
cells for synchronous component calls. Shared references allow atomic stores to
guest-owned atomic fields visible across aliased arguments and nested calls;
host-backed atomics require a host operation that preserves atomicity.

A component can return a reference into a borrowed argument (directly or in a
record of references); on return, the interpreter maps each descriptor back to
its input and field and establishes the borrow on caller storage before closing
the component (so releasing an atomic lock updates the original lock).

`poll_host_computation` returns `HostComputationPending` when a synchronous host
call needs executor work, keeping prepared arguments and borrowed storage live
without repeating effects or recharging work. It is an executor pause, not a
language suspension, and cannot authorize component installation. External
provider readiness uses `poll_effect_readiness` at a checked suspension
crossing. The Build application schedules product queries, not either hook.

When a checked call parks, `AwaitingEffect` identifies the instruction and
visit: polling the same park returns the same occurrence, while another call or
later visit returns a new one. Observing it never answers the provider or grants
resumption. Passing it to `recheck_suspension` skips stale notifications and
polls the original provider on matching ones without declaring readiness.
Work-budget pauses have no suspension occurrence.

Hosts read storage via `TerminalInstance::observe_storage` by root and
declaration path: normal return exposes the result or borrowed arguments; a
pending synchronous host call exposes borrowed arguments; external waits and
interrupted runs expose nothing; owned inputs expire with the entry frame. The
Build driver reads returned plans this way, checking active cases before reading
sum fields.

Byte readback borrows the instance instead of copying: `TerminalByteRead::len`
lets the host reserve storage before `copy_to` fills a caller buffer, keeping
scalar-backed byte windows scalar-backed. Publication requires this, though
Terminal storage accounting is still partial:

- Owned byte storage reserves full logical length before allocation; aliases
  share the lease (keeping full storage reserved), copy-on-write reserves
  replacements first, boundary buffers follow the same rules, and retirement
  frees live bytes (not consumed work).
- [Runtime rows](memory/primitives.rs) charge one cell per live scalar or
  structural table entry (including staged bindings and cleanup preflight),
  keeping edge reservations until commit/abort; replacements keep their cell and
  moves/joins transfer leases without double-charging.
- Root activations and saved call headers each reserve one cell before creation
  ([calls.rs](instructions/calls/calls.rs)); returns release saved headers while
  the root stays reserved until close. Refused captures preserve outgoing
  cleanup continuations without advancing the caller or allocating unpaid
  frames.
- Packed scalar arrays charge one cell per element; snapshots and writes reserve
  copies first, inspection clones share read-only backing, and returned payloads
  stay charged until the last inspection drops.
- Descriptor tables (array, byte, element-view, primitive-loan,
  aggregate-backing) share the paid row owner across staging, saved frames,
  joins, and returns (even empty arrays need a cell); refused returns keep
  state until discarded.
- Shared scalar fields, primitive backing/lookups, references, byte fields,
  views, cases, and host atoms use the same owner in execution and staging:
  snapshots reserve before copying, pruning retires rows, updates reuse cells,
  first init reserves before clearing origin, and publication checks every table
  before retiring source storage.
- Frame ledgers, live claims, grants, backing owners, split associations, and
  claim descriptors are charged up front (split/merge pays for all candidate
  descriptors before consuming source claims, then drops unused ones); release
  and merge retire removed cells.

Tests check exact and one-cell-short budgets across work pauses, borrowed/loaded
artifacts, local/entry mutation, and readback, confirming sticky faults without
repeated effects and full teardown cleanup. Provider ledgers/descriptors and
cumulative result storage are not yet accounted, so partial snapshots cannot
serve as production Build usage receipts.

A failed run retains its host fault and unfinished state: calling it again
returns the same fault without recharging or re-running even if capacity frees
up, provides no normal readback, and cannot close a busy instance. Only explicit
pauses can resume.

Checked-provider candidates only list availability, not host choices.
`TerminalProgram::admit_runtime_supplies` merges explicit host-import selections
with a sealed checked installation into a program-bound selection used by
preflight, instantiation, and dispatch—rejecting duplicates, conflicts, unknown
slots, wrong programs, and external-completion imports before any effect,
without granting adapter or ProcessExit permissions. `TerminalInstance::import`
reports actual demanded imports (including explicit selections with retained
alternatives), while `TerminalProgram::imports` stays the default catalog;
unselected candidate slots still require a checked installation rather than
falling back to host imports.

Remaining embedding gaps: instances expose only the module entry (no secondary
exports), non-scalar/unit adapters require manual `TerminalImportAdapter`
implementations, and public component entry descriptions live outside this
crate. Raw `TerminalEffectHandler` is the low-level hook beneath embedding, not
an admitted binding API.

Checked assembly follows the
[instruction interpretation contract](../../../wiki/spec/language/assembly.md#interpreted-execution):
reusing value/place/transition ops, keeping scratch block-local, preserving
memory/environment effects across calls and work pauses, and requiring target
environments to supply every operation before execution (generic Unit responses
never define instruction semantics). End-to-end coverage is tracked under
**INTERPRETED-ASSEMBLY**. Former test `terminal_entry_writeback` no longer
exists, so no single test currently covers all embedding guarantees end to end.

## Cyclic execution

The interpreter runs verified natural-ranked scalar, plain-owned-input,
immutable-view, receiver, and primitive-local graphs under the
[control contract](../../../wiki/spec/terminal-psi/control_flow.md). The legacy
one-machine structural Unit countdown uses its own verifier entry, rewriting
`0 < remaining` to `1 <= remaining` and checking exact subtraction before
creating resumable state. Running here grants no native, fixed-work,
provider-installation, or mixed-work permissions.

[terminators.rs](instructions/terminators/terminators.rs) captures all operands
before cleanup and installs successor bindings atomically: affine inputs move
once, Unrestricted descriptors stay reusable (rebinding changes only the
descriptor place), missing/duplicate owners and overlapping move/discard fail
before mutation, and work suspension preserves uncommitted edges. Projected
affine operands keep subtree backing and leave their maximal live complement for
cleanup; case paths check discriminators first, move only active payload
siblings, and keep common fields in their separate namespace without extra
copies. Qualifications validate against runtime memberships rather than
destination declarations. Claim-bearing projected owners and reference-bearing
exclusive aggregates still use separate transport. Exact unqualified mutable
byte-view parameters retain field loans; plain mutable/write-only aggregate
parameters keep subtree backing (source declarations limit access); state edges
carry roots and paths instead of manufactured references; qualified bounded
owners keep immutable byte snapshots across states.

## Calls and work

Once signatures and arguments are prepared, Unit, scalar, and structural calls
share one call-frame transition without extra input-path or qualification
restrictions on structural results. Returned reference storage is captured after
staging owned arguments and checked at completion so returned wrappers, bytes,
and memberships reach the caller only on success.

Calls are billed before entering the callee, so resuming after a budget pause
inside the callee never double-charges or repeats the call. Callee crashes keep
their exact site and edge charge without inventing a caller crash. General
recursive calls fail until tail or ranking proofs are admitted; cyclic blocks
use the verified route above. Installed checked Unit providers pass ordered
scalar arguments through the normal binder beside structural arguments (Unit
return does not imply zero parameters), replay signatures, and preserve frames
across pauses. Fixed-work composition keeps normal-return and crash bounds
separate so only normal returns add remaining caller work. Checked-provider
structural returns transfer actual claims (including linear children of affine
records) via the path-based binder instead of fabricating claims from result
declarations; only the admitted crossing adds authorized root qualifications,
while direct adapter calls keep their declared result contract.

## Primitive array results

[Scalar array storage](memory/records_and_arrays/scalar_array/scalar_array.rs)
builds and returns complete unrestricted primitive arrays into fresh caller
places for ordinary and checked-provider structural calls. Return preflight runs
before billing work or restoring frames so budget exhaustion never publishes
partial results or repeats finished calls, preserving nested/empty dimensions,
booleans, and IEEE bits. Unit, scalar, and structural calls copy whole owned
unrestricted arrays into callee parameters without clobbering repeated
arguments; state transfers capture all incoming arrays before committing so
parallel transfers cannot overwrite operands. Installed providers use the same
return path after conformance/installation replay. Host preflight rejects opaque
host IDs as array payloads before running the handler. Borrowed/projected array
results are unsupported (borrowed byte arrays use a separate path); Omega's
result-home and target transport code owns native lowering.

## Primitive local storage

[primitives.rs](memory/primitives.rs) allocates fresh referents per activation
or loop reentry. Borrowed calls share backing, reads copy current scalars (so
earlier snapshots survive writes), suspension preserves storage, and block exit
reclaims it without affine cleanup. Local IDs never collide with declared places
or host IDs. This provides no native allocation or owned local escape
([structural access](../../../wiki/spec/terminal-psi/structural_access.md)).

## References stored in records

[Record storage](memory/records_and_arrays/record/storage.rs) stages descriptor
relocation alongside record construction: repacking updates owner and field
path, never the underlying primitive backing.
[references.rs](memory/references.rs) resolves typed paths ending in `Referent`;
whole-owner cleanup drops descriptor subtrees without freeing borrowed storage,
while the verifier checks loan ancestry and cleanup order. Return preflight
matches every returned leaf's backing against its bound formal before
transferring the record to the caller, preserving descriptor ownership across
owned affine arguments, moves, repacks, and nested calls (stored expectations
create no extra owners or loan permissions). Opaque entry/host IDs cannot supply
nested reference wrappers, and host loans borrow existing backing rather than
forging references from native bytes.

## External storage loans

Ordinary primitive arguments keep their live storage; local array elements stay
in their suspended owner's frame while callees, successors, and stored
references borrow them without copying. Stricter host checks apply only when an
external adapter receives a payload buffer.

`TerminalEffectHandler::handle_effect` receives the effect and a
`TerminalEffectMemory` view for the duration of the call. It returns one
`TerminalEffectResult` or a rejection. Port writes require `Unit`. Scalar-only
handlers call `require_empty` to reject staged loans and guest memory.
Wasm imports receive `Wasm` only when no loans are staged.

`TerminalEffectHandler::storage_requirements` requests structural arguments.
`TerminalEffectMemory::Buffers` delivers `TerminalBoundaryStorageBuffer` values
(primitive endpoint or complete active aggregate, carrying argument index and
access mode without exposing internal handles) beside byte buffers. Mutable
replacements stage typed contents; shared borrows cannot replace them. The core
captures original local, field, and array-element homes before dispatch
(including suspended callers), validates staged payloads and original
restrictions before publishing, never re-resolves scalar sources afterward, and
guards against cross-invocation swaps with per-buffer tokens.

Aggregate contents name cases, not native discriminator integers. Exclusive
replacements may switch the active case only with complete valid contents,
clearing stale payloads and preserving the referent ID (including byte-array
backing) while keeping common and payload namespaces separate. Opaque children
must keep their original storage (host bytes cannot forge permissions or
pointers); mutating opaque children or inline byte fields remains an unsupported
codec limitation rather than a language rule. Native adapters own layout, tag
encoding, and prefix coverage; padding, descriptor bytes, and inactive payload
bytes carry no semantic meaning.

Only unqualified, initialized shared or mutable loans are accepted: write-only
inputs and qualified owner storage fail before dispatch (plain formals never
weaken caller restrictions). Exclusive aggregate loans may inspect an atomic
field without forming a scalar reference; shared loans omit it (native adapters
may read disjoint prefixes but cannot snapshot atomic bytes). Legacy byte-only
adapters reject storage loans before effects. Checked provider bodies borrow
live storage directly and can forward it externally without risking stale-copy
writebacks.

## Bounded byte fields

Whole-field replacement binds live backing to the structural referent, path, and
field, persisting length reads and indexed writes across calls and pauses.
Indexed writes check live extent before mutating and copy-on-write shared
immutable backing without affecting literals or sibling fields. Opaque inputs
provide no initialized field bytes (measuring or indexing fails rather than
assuming empty/zero storage). Native byte-field lowering stays separate.

An initialized bounded byte field can supply an unqualified mutable boundary
parameter (retaining referent, path, and capacity without making bounded storage
interchangeable with views) and can pass into Unit helpers as a mutable byte
view on admitted field-only paths without copying.
The effect carries pre-call bytes. The accompanying `Buffers` view carries
writable buffers. `TerminalBoundaryByteBuffer::bytes_mut` edits in place
without resizing or exposing unused capacity, while `replace` works only on
whole bounded owners (rejecting ordinary views even at equal length). Loans,
extents, and responses validate before commit; traces log pre-call bytes and
`structural_byte_sequence_field` reads committed writes. Handlers lacking this
callback reject mutable buffers before effects, and missing storage always
fails.

Installed checked providers receive a frame-owned mutable field binding (not a
copy) that can forward through helpers or reborrow externally, committing each
external call directly to the original field without restoring entry snapshots
on return. Equal opaque IDs without the binding grant no mutable loan. Byte
reads and subslices still require immutable bindings; native forwarding and
`read_line` lowering remain separate.

Fixed-view lengths and indexed writes on parameters use the live mutable loan
(length = live extent, never capacity), checking index, byte, and saved length
without resizing. State transfers capture bindings before work/commit, reject
aliased mutable arguments, and preserve writes across calls and pauses; shared
immutable storage copies on write without altering siblings or untouched
suffixes.

The [bounded-input contract](../../../wiki/spec/resources/bounded_input.md)
writes into a supplied slice and returns count plus line/EOF/full status (with
ZII Invalid meaning no result) instead of replacing the owner; callers,
providers, and engines must migrate together. Existing tests pin current
replacement/forwarding behavior; ordinary whole-field stores remain supported.
Encoding qualifications require checked library validation of the written
prefix—writeback grants none.

## Fixed byte arrays

`TerminalExecution::start_artifact` (the only start entry since `8e2dc8b8ade91`)
accepts a host-authorized artifact and initialized fixed-array contents via
`TerminalStructuralInputs.byte_arrays` keyed by argument and relative field
path. Each entry must match an unqualified `FixedArray(u8, LENGTH)` with exactly `LENGTH`
bytes; duplicate referents, mistyped paths, and fabricated storage fail, and
opaque roots imply no initialization. `structural_byte_array` inspects backing
by referent ID and path.

Ordinary helpers and installed checked providers can borrow whole arrays or
admitted record-field arrays as mutable byte views, sharing the array binding
across calls and block transfers with fixed length `LENGTH` and preserving untouched
elements across pauses. External calls stage the selected range (including from
suspended frames); `bytes_mut` writes that fixed range and commits back to the
captured array and offset without re-resolving places, keeping unread suffixes.
Fieldless array bindings stay distinct from bounded-field loans so `replace`
cannot resize an array. This input route does not implement source-owned
construction or native storage.

## Boundary responses

[boundary_effects.rs](embedding/boundary_effects/boundary_effects.rs) separates
Unit, scalar, and opaque structural results from explicit `Crash(Trap | Abort)`
responses. A host crash is accepted only if the program published a matching
cause whose guard holds for the evaluated scalar inputs (a true guard also
allows normal return). IEEE comparisons use exact operand bits including
unordered NaN; mathematical-integer guards reuse proof admission's exact
semantics (including wide intermediates) with pre-allocation traversal and
arithmetic bounds (hitting those limits reports a distinct error from a false or
unsupported guard). Verifier outcome validation reuses the same positional
substitution and closed scalar arithmetic.

A Trapping primitive whose exact value does not exist crashes with `Trap` at
`TerminalCrashSite::Operation` before publishing any result, carrying the
machine-local live claim frontier with no wrapped or saturated substitute.

Valid boundary crashes record a tagged machine/block/operation/boundary site and
keep the attempted call in the effects log (which records inputs and expected
receipts, not completion). Crashes commit no result, receipt, disposal, byte
writeback, later operation, or cleanup (though host side effects already run
cannot be undone), and resuming repeats the crash without recharging or
re-invoking. Operand crashes keep their edge and abort the enclosing call.
Installed-provider refinement and native support stay separate; saved Psi
inspection reconstructs the static
[`TerminalTraceV1` observation profile](../compiler/psi/artifact/wire/README.md#observation-profile).

Structural responses currently carry an exact type, qualifications, opaque ID,
and empty path; linear results, result claims, projected qualifications, and sum
inspection are unsupported. Preflight rejects unsupported results before host
effects, and responses validate before committing results or claims.

Entry records and fixed arrays with bounded integer fields require explicit
values for every bounded field (even unread ones), checked for type and range
before startup while rejecting missing, duplicate, or conflicting aliases
(unbounded fields keep deferred checks; arrays validate incrementally). Opaque
inputs/results containing bounded integers at any depth and bounded sums/mixed
shapes lacking a selected case fail before handlers run, without restricting
valid scalar-case construction or internal transfers.

`EstablishScalarCase` builds a selected payload from typed scalars (including
restricted integers) into one placed home with discriminator and scalar payload
cells, surviving suspension and staging selected parameters before disposing of
the whole result. Public scalar-case payloads are import/export snapshots rather
than a second local storage format. Affine cases get normal whole-root cleanup;
opaque host values cannot supply case observations; calls move affine cases
once, copy unrestricted cases, and borrow caller homes (mutable whole-case
borrows can switch cases); host scalar-case results validate before storing.

`EstablishStructuralCase` creates runtime cells under a fresh root for scalar or
structural payloads and mixed common fields: discriminator in case storage,
common fields as member cells, and scalar payload members as case-payload cells
(separate namespaces preserved across every copy/move). `StructuralCase` reads
the stored discriminator and binds selected payload scalars from those cells.
Atomic field initializers establish original cells (not atomic events or
immutable snapshots) retained by shared calls. Atomic access to record and mixed
common members shares the member namespace while preserving prior observations
and exact locations (native lowering independently checks post-tag offset and
alignment); direct atomic payload access still needs case-location and
atomic-event lowering.

Host response validation cannot verify allocation or freshness—hosts must return
legitimate owned values. Rejections restore interpreter state, not external host
effects; post-completion budget pauses must not repeat effects. None of this
extends native provider support.

Disposing leftover owned values validates and charges the owning edge before
mutating (jumps materialize scalar arguments before disposal and binding); on
budget exhaustion, leftover ownership, producer/result roots, and claim maps
stay live without making partly moved ancestors whole again.

Structural copies and constructor staging iterate
[structural storage](memory/records_and_arrays/structural_storage/structural_storage.rs)
ranges sorted by carrier ID before path and field to avoid scanning unrelated
carriers while still verifying full paths. Overlapping copies and
moves stage shared storage before pruning either side so they keep their
snapshot without granting access to borrowed cells.

A complete affine value can move directly into a vacant local of the same
plain type. The compiled move keeps the local's paid binding and whole
ownership entry, transfers the backing identity, and consumes the source.
Partial constructors and projected stores need the general store rules.
If another binding or loan might observe either identity, the interpreter
falls back before mutating either operand.

[Storage lifetimes](memory/records_and_arrays/structural_storage/retirement.rs)
follow owners and projected loans across calls, cleanup and block transfers.
A transfer installs incoming bindings before releasing outgoing ones. Rows
are released when the final owner and loan end, including temporaries
consumed within a single block.
