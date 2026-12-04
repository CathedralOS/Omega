# Psi containment audit

This audit completes step 5 of [Psi admission and interpreter preparation](psi_claim_admission.md#implementation-work).
It checks the interpreter, embedding, and runtime host against the containment
rules in [Ownership and lifetime](../../spec/build/embedding.md#ownership-and-lifetime),
[Execution and interference](../../spec/build/embedding.md#execution-and-interference),
and [Closing and failure](../../spec/build/embedding.md#closing-and-failure),
audited on `main` after #6468.

**Audited implementation.** The embedding now supports untrusted interpretation:
a host can admit an artifact without trusting its producer and run it under
adapters that enforce their own safety rules (see
[Contained interpretation](#contained-interpretation)). Every other path still
requires explicit host trust in the exact artifact and producer, and native
lowering never accepts a contained artifact. Hosts can discard a faulted,
stopped, or waiting guest using the four-step sequence (see [Discard](#discard)).
Open items are listed under [Remaining](#remaining).

## Routes into execution

| Route | Gate | Evidence |
| --- | --- | --- |
| `omega run <program.psi>` | Without `--trusted-artifact`, `open_run_program` decodes under `PsiLoadLimits` and admits the artifact for contained interpretation. Runtime admission picks host bindings, and the interpreter runs it under `TerminalRuntimeContainment`. See [Contained runtime admission](#contained-runtime-admission). | `application/src/saved_program/input.rs`, `application/src/execution/contained.rs`; `saved_psi_without_producer_trust_runs_contained` |
| `omega run --trusted-artifact <manifest-id> <program.psi>` and native compilation of saved Psi | `--trusted-artifact` identifies the host-trusted artifact. `open_trusted_program` decodes under `PsiLoadLimits` and authorizes it. Native compilation of saved Psi always requires this flag. | `application/src/saved_program/input.rs`; #6458, #6462 |
| `omega psi inspect --artifact` | Inspection only. Decodes under the size cap and work budget and never runs guest code. | `application/src/inspection/inspection.rs`; `named_psi_inspection` tests |
| Embedding: `TerminalProgram::admit`, `retain_authorized`, `TerminalExecution::start_artifact` | Each requires `&AuthorizedTerminalArtifact`. `borrow` and `retain` reject received code. Only `authorize_terminal_artifact` builds an executable copy. | `received_artifacts_execute_only_with_host_trust_in_their_exact_bytes`, `only_authorization_records_host_acceptance` |
| Runtime host: `HostedTerminalProgram::prepare`, component preparation | Rejects unauthorized received artifacts with `InvalidProvision`. | `interpreter/host/src/execution/execution.rs`, `execution/components.rs` |
| Native lowering | Image emission, component emission, foreign-adapter compilation, and the optimizer all require `AuthorizedTerminalArtifact`. Runtime admission accepts `AdmittedTerminalArtifact`, which may also be contained. | `psi-to-native` driver; `contained_saved_psi_is_admitted_for_the_interpreter_and_refused_native_code` |
| Contained interpretation: `TerminalProgram::admit_contained`, `TerminalRuntimeContainment` | Takes `&ContainedTerminalArtifact` from `admit_contained_interpretation` without producer trust. See [Contained interpretation](#contained-interpretation). | `a_contained_guest_needs_an_account_and_contained_adapters`, `an_untrusted_artifact_runs_only_with_containable_grants` |

Authorization replays execution-only checks (`prepare_received_execution`) and
charges them to the same load budget, so a module the checker would reject never
runs (#6460, #6462).

## Contained today

| Property | How it holds | Evidence |
| --- | --- | --- |
| Denied host access | An instance refuses to start if any required import or external completion is unbound (`TerminalInstanceError::UnboundImports`, `UnboundExternalCompletions`). Calling an unbound boundary slot fails as an effect error instead of reaching the host. Filesystem and clock bindings expose only explicitly granted services. | `embedding/program/program.rs` `invoke`, `ImportDispatch::adapter_at`; `a_filesystem_name_without_its_core_schema_supplies_no_authority`, `modeled_stream_supply_does_not_authorize_native_descriptor_namespace`, `authorized_native_route_translates_only_guest_namespace_descriptors` |
| Forged handles | Guest file descriptors index the instance's private table and return `EBADF` if out of range. Native loans identify their home by era and ordinal and reject foreign incarnations. Dispatch rejects forged provider frontiers before calling any handler. | `host/native-worker/src/private_filesystem/private_filesystem.rs`; `pointer_links_use_worker_homes_and_reject_foreign_incarnations`; `ordinary_dispatch_refuses_missing_and_forged_provider_frontiers_before_the_handler` |
| Forged facts and qualifications | Authorization never trusts received facts: it replays structural memberships, external-completion providers, and dynamic view results. Host-supplied access-view referents are checked per instantiation, and runtime checks re-verify actual values on every store and read. | #6460; `validate_access_view_referent`; `resident_primitive_and_packed_array_recheck_restrictions_on_every_read` |
| Stale and cross-instance access | Provider storage crosses instances as copied bytes with an extent and profile charged to the receiver's account — never as a shared handle. Stale resident reads fail. Each instance owns its execution state. | `memory/providers/providers.rs` `bind_provider_storage`; `resident_reference_reads_live_contents_and_refuses_shared_writes_and_stale_reads`, `live_reference_owner_keeps_stale_resident_reads_from_reaching_the_storage_handler`; `a_paused_instance_keeps_its_activation_until_it_settles` |
| Provider permissions | Region supplies must match exact bytes and operations; structural permissions never relax scalar transfer limits. | `interpreter/tests/storage_access_policy.rs` |
| Quotas | Provider storage charges the invocation's `EvaluationInvocationAccount` when present. `TerminalOutputLimits` caps hosted output. Host exhaustion returns `TerminalInstanceError::sponsor_exhaustion`. | `bind_provider_storage`; `registered_output_ceiling_stops_only_the_exhausted_invocation` |
| Work exhaustion | Running out of work budget pauses with `SponsorExhausted` while keeping the activation intact. `close` returns `Busy`, and resuming continues the same activation without repeating finished effects. | `a_paused_instance_keeps_its_activation_until_it_settles`; `entry_results_capture_successful_operation_once_across_work_pauses`; `an_exhausted_work_budget_reports_an_unfinished_execution` |
| Faults | Interpreter errors latch onto the execution's failure field (`self.failure`). Every later resume returns that error without running guest code. | `TerminalExecution::resume_with_components` (`self.failure`) |
| Closing a settled instance | `close` stops entry, observation, provider-storage return, and binding. Calling `close` on a paused or waiting instance returns `Busy` and keeps ownership. | `a_paused_instance_keeps_its_activation_until_it_settles` |
| Loading | One host budget covers parsing, validation, and execution preparation, reporting exhaustion separately. | #6462 |

## Discard

`TerminalInstance::discard` implements the four-step sequence from
[Closing and failure](../../spec/build/embedding.md#closing-and-failure).

| Step | How it holds | Evidence |
| --- | --- | --- |
| Prevent resumption and new guest-originated host calls | A discarded instance rejects every `invoke` with `TerminalInstanceError::Discarded` and refuses new bindings. Adapters run only to cancel and settle. | `a_late_completion_after_discard_settles_without_resuming_the_guest`, `a_discarded_paused_instance_never_resumes` |
| Request cancellation | Calls `TerminalEffectHandler::request_effect_cancellation` on the waiting adapter, releasing nothing until the provider confirms. A pending component call discards its provider instance the same way. | `a_confirmed_cancellation_settles_the_discard_at_once`, `discarding_a_consumer_mid_call_settles_its_component_providers_host_operation` |
| Reclaim only disposable interpreter storage | Drops the execution state except for the waiting call, keeping its argument buffers and referenced provider homes alive. | `an_uncooperative_provider_keeps_its_storage_retained_and_charged` (releases the rest of the guest's charge) |
| Retain provider-held storage; consume late completions | Each subsequent `discard` calls `settle_abandoned_effect`, which settles without running the effect or resuming the guest. Storage still held by the provider stays charged and keeps `close` returning `Busy` until settled. Provider refusals settle nothing. | `a_late_completion_after_discard_settles_without_resuming_the_guest`, `an_uncooperative_provider_keeps_its_storage_retained_and_charged`, `a_faulted_guest_keeps_its_provider_operation_until_it_settles` |
| Unreaped native provider | Dropping an unreapable `NativeProviderProcess` quarantines its process, session, and homes on the current thread instead of freeing them. `native_provider_quarantine` reports retained bytes, and `settle_native_provider_quarantine` frees an incarnation only after reaping it. The runtime host drains the quarantine before starting a new provider. | `an_unreaped_provider_keeps_its_homes_retained_until_it_is_reaped` |

The component test builds a caller and a separate provider from Omega source,
where the provider parks on its own host import. A host wakeup lets the caller
return normally. Discarding the caller first sends one cancellation request to
the host and keeps retained storage charged until settlement. Because the wait
relies on an external wakeup, it does not test internal synchronization cycles.
See
[`discarding_a_caller_settles_its_parked_component_without_resuming_either_guest`](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/src/tests/operational_effects/guest_discard/component.rs).

Default settlement assumes a polling adapter: without a custom contract, an
adapter counts as settled once it reports the readiness and completion that
normal resumption would have consumed.

## Contained interpretation

| Rule | How it holds | Evidence |
| --- | --- | --- |
| Admission without producer trust | `psi_authorization::admit_contained_interpretation` replays execution-only checks under the load budget and returns `ContainedTerminalArtifact`. Its inner artifact still sets `requires_host_trust`, so `TerminalProgram::borrow`, `retain`, and native verification reject it. `TerminalProgram::borrow_admitted` accepts it only as contained. Only the authorization crate can call the codec hook. | `contained_admission_grants_interpretation_without_producer_trust`, `only_authorization_records_host_acceptance` |
| No native lowering or fact-driven optimization | Both require `AuthorizedTerminalArtifact`, which contained admission never creates. Runtime admission stops before either runs (see [Contained runtime admission](#contained-runtime-admission)). | `contained_saved_psi_is_admitted_for_the_interpreter_and_refused_native_code` |
| Bounded storage | Contained programs require an `EvaluationInvocationAccount` to instantiate. | `a_contained_guest_needs_an_account_and_contained_adapters` |
| Bindings enforce dynamically or are unavailable | `TerminalInstance::bind_import` rejects any adapter whose `serves_contained_execution` is false (`UncontainedAdapter`), and rejects component bindings. | `a_contained_guest_needs_an_account_and_contained_adapters` |
| Runtime host grants | `TerminalRuntimeContainment` runs the contained artifact under its account, requires output limits, and rejects native providers, native services, and all filesystem delegations except standard streams or mapped directories. | `an_untrusted_artifact_runs_only_with_containable_grants` |

Review of each runtime host binding:

| Binding | Contained | Why |
| --- | --- | --- |
| Numeric, absolute value, affine transform, integer division, integer parsing, network address, descriptor mode | Yes | Pure safe Rust on copied values and private per-invocation state; nothing escapes or touches the host. |
| Buffered output | With output limits | Writes only to the invocation's capped buffers. |
| Descriptor I/O | With output limits, and with no filesystem, standard streams alone, or mapped directories | Finite replay input and capped private output. Standard-streams mode returns `EBADF` for all other descriptors. Mapped mode accesses only descriptors opened inside mapped directories, never host standard streams. Host-namespace descriptors call the host kernel directly. |
| Clock | Snapshot, or live time under a wait ceiling | Snapshot time is private and simulated. `TerminalClockEnvironment::HostWithin` rejects any wait exceeding its remaining ceiling before sleeping; unbounded `Host` time is disallowed. `a_live_wait_ceiling_refuses_waits_past_what_remains` |
| Allocation emulation | Yes, charged to the invocation account | `calloc` reserves one cell and its bytes on the guest's account, returning null if funds run out. `free` returns the bytes while keeping the cell so addresses never reuse. `a_charged_ledger_bounds_live_allocation_by_its_account` |
| Linux filesystem over mapped directories | Yes | Resolves paths component-by-component under a pinned directory handle without following symlinks. Names relative to an issued directory fd must be a single normal component; the adapter resolves through guest mounts, verifies the parent still matches the issued directory, and rejects child mount roots or replaced parents. `fchmodat` affects only the pinned regular file or directory. Symlink leaves are rejected, only regular files and directories open, operations outside the allowlist return `EOPNOTSUPP`, renames and links cannot cross mappings, and read-only mappings block all writes. Errors return as Linux errno. `a_readonly_fd_does_not_authorize_metadata_writes_or_symlink_escape`, `a_directory_descriptor_names_only_its_own_children`, `a_mapped_chmod_changes_only_the_granted_object`, `a_contained_run_gets_its_working_directory_or_the_explicit_mappings` |
| Windows filesystem over mapped directories | Yes | Normalizes paths into a guest root (rejecting `..`, drive letters, UNC prefixes, and alternate data streams) and resolves under a pinned directory handle without following symlinks or NTFS junctions. Opens use handle-relative `NtCreateFile` with `FILE_OPEN_REPARSE_POINT`, require `FILE_TYPE_DISK`, and reject reparse leaves except for metadata-only opens. Guest handles index a private table, renames and hard links use handle-relative NT calls rejecting cross-mapping targets, `GetFinalPathNameByHandleW` returns only the guest path, and read-only mappings block writes on both path and handle calls. Mapped mode rejects `CreatePipe` and relative `NtOpenFile` before guest effects. Errors return as Win32 errors. `mixed_readonly_and_readwrite_mappings_enforce_confinement_and_live_reads`, `ntfs_junction_inside_mapped_directory_cannot_escape_the_grant`, `default_working_directory_grant_confines_source_contained_and_trusted_saved_runs` |
| Linux or Windows filesystem over the host namespace or a host directory | No | Calls the host kernel directly on the host namespace. |
| Native provider | No | Runs foreign native code. |

## Contained runtime admission

Runtime admission accepts contained artifacts so the interpreter can select the
host's reviewed bindings for untrusted saved Psi. Jarod chose this over a
separate contained planner to avoid duplicating provider selection and target
binding. Stages shared between runtime admission and native compilation accept
either admission; every stage after runtime admission requires producer trust.

| Rule | How it holds | Evidence |
| --- | --- | --- |
| One admission type for shared stages | Stages 00–02, realization admission, and runtime provision planning accept `psi_authorization::AdmittedTerminalArtifact` (authorized or contained). Target folding keeps contained artifacts contained. | `psi-to-native/driver/inputs/published_application.rs`, stage 01 `published_application.rs` |
| No optimizer | Stage 04 `admit_abstract_body` rejects contained artifacts with `ProducerTrustRequired`. | `abstract_input.rs` |
| No image, components, or foreign adapters | `produce` rejects exports and suppliers for contained programs, attaches no native foreign adapters, and requires authorization before image planning. `compiler::CompileRequest::Native` rejects `Program::ContainedPsi`. | `contained_saved_psi_is_admitted_for_the_interpreter_and_refused_native_code` |
| Compile-time evaluation stays contained | Calling policies and scalar conditions evaluated during runtime admission use `TerminalProgram::borrow_admitted`, running contained guest code under an invocation account. | `a_contained_guest_needs_an_account_and_contained_adapters` |
| CLI grants | `omega run` gives every standalone run (source, contained saved Psi, and `--trusted-artifact`) the host's reviewed package bindings, standard streams, no native providers or host services, and mapped directory grants: the caller's working directory read/write at `/` by default, or explicit `--run-directories-readonly` / `--run-directories-readwrite` mappings. Contained runs also enforce live-wait and output ceilings. Any required binding that cannot honor those grants (native providers, sockets, program launch, or targets lacking a mapped filesystem adapter) fails before guest effects. | `saved_psi_without_producer_trust_runs_contained`, `a_contained_run_gets_its_working_directory_or_the_explicit_mappings`, `a_contained_run_gets_no_network`, `a_contained_run_launches_no_program`, `default_working_directory_grant_confines_source_contained_and_trusted_saved_runs`, `unconfinable_provider_and_cross_target_filesystem_refuse_before_guest_effects` |

## Remaining

The standalone CLI never falls back to the raw host filesystem or launches
unconfinable native providers on any target. Matching Linux hosts
(`linux_x86_64`, `linux_arm64`) and Windows hosts (`windows_x86_64`,
`windows_arm64`) enforce mapped directory grants directly. Hosts without a
mapped filesystem adapter (currently `macos_arm64`, plus cross-target filesystem
runs) reject filesystem-binding programs before guest effects per the
[standalone contract](../../spec/build/embedding.md#standalone-interpretation)
until macOS gets a mapped POSIX adapter.
