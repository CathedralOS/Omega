# Native artifact custody

Start at [native_artifact.rs](src/native_artifact/native_artifact.rs). `NativeArtifact` bundles the canonical Terminal artifact, target object, executable image, and selected provider records.

The [image builder](src/native_artifact/native_artifact.rs) takes a published fragment and a target request. `ProgramImageInput::emit` produces a Direct or Dynamic-ELF image. `NativeImageArchive::publish` then checks the object's provider closure and binding authority against the retained archive and seals the artifact. The emitter has no access to the archive.

[Provider admission](../../../../representations/abstract-operations/verified-optimization-input/src/foreign_calls.rs) resolves each boundary to a plan index and digest, normalized binding and inline-run classification. It records ordinary calls and external completions by invocation site. The fragment carries those records, operator coverage, layout facts and the entry contract through selection and framing into emission.

Private bodies carry their own admitted namespace and boundary coverage into composition. Physical verification checks those facts on each linked body. Mixed function signatures come from emitted function facts. Component publication adds the image locator and stack obligation to the verified portable closure.

[Component publication](src/component_description.rs) writes selected provider receipts, emitted stack demand, and image identity into the component description. The [component reader](../../../../verification/component-description/description.rs) rebuilds verified export and permission lists from the embedded Psi artifact.

The rest of the lifecycle lives in `native_artifact.rs`. `from_emitted_parts` seals the artifact over the freshly emitted bytes without deriving physical evidence or replaying checks, as required by the [machine-state evidence spec](../../../../../../../../wiki/spec/build/machine_state_evidence.md#native-emission-and-backend-testing) so ordinary builds publish directly and artifact identity does not depend on a second pass. `from_replayed_parts` reconstructs an artifact from saved records, and `validate` replays cross-checks (including fresh physical-evidence derivation) before returning it. Receiver policy checks belong to ecosystem acceptance rather than a default deny-all check on emission. Structural validation alone grants no receiver permissions; removing the mandatory producer check is tracked by `TWO-AXIS-TERMINAL-AUTHORITY-REVIEW`.

Supporting modules:

- [dynamic_elf.rs](src/native_artifact/dynamic_elf.rs): separate non-installable dynamic-ELF product with its own reconstruction and checks.
- [provider_execution.rs](src/native_artifact/provider_execution.rs): checks required provider executions against admitted boundary supplies and foreign calls, checks exact stack contributions, and compares all selected-plan reports. Direct artifacts supply image rows while dynamic ELF supplies object rows after replaying its image, sharing the same requirement checks.
- [identity.rs](src/native_artifact/identity.rs): serializes exact identity fields, including foreign-call records, without replacing replay.
- [native_artifact.rs](src/native_artifact/native_artifact.rs) and [mixed_structural_scalar.rs](src/native_artifact/mixed_structural_scalar.rs): narrow semantic-to-object checks shared by both products.

[publication.rs](src/publication.rs) defines executable publication digest domains, checks producer executable evidence, and writes self-verifying receipts. `PreparedExecutablePublication` verifies required text and function evidence before installation and binds its receipt to the installed path. The compiler selects products and installs files without building the native digest chain; replaying a receipt detects modified content or file mode but grants no receiving or execution permissions. `DynamicElfPublicationReceipt` uses a separate digest domain for dynamically linked ELF files so they can never pass as direct images.

[fragment_object_publication.rs](src/fragment_object_publication.rs) (`publish_fragment_object`) binds a physical-entry adapter to its emitted callable and checked entry plan. The image backend's `physical_entry` module implements the ABI bridge, calling the source adapter and keeping its return value without inventing storage roots or replacing its handoff. [physical.rs](src/physical/physical.rs) independently rebuilds and holds physical evidence. Only receivers and audits run it: `validate` derives it to catch contradictions, and `RetainedNativeArtifact::physical_evidence` returns it for audits; the artifact itself stores neither evidence nor gaps. In [evidence.rs](src/physical/derivation/evidence.rs), derivation traces surviving occurrences back to sources and delegates boundary evidence to three modules:

- [hosted_builtins.rs](src/physical/derivation/hosted_builtins.rs): hosted builtin catalog and records of each builtin's arguments, result, and emitted bytes.
- [provider_settlements.rs](src/physical/derivation/provider_settlements.rs): matches accepted provider bindings and tracks port effects.
- [foreign_calls.rs](src/physical/derivation/foreign_calls.rs): rebuilds normalized foreign-call evidence (argument placement, callbacks, import relocations); [fragment_custody.rs](src/physical/derivation/fragment_custody.rs) matches fragment-published imports to selected calls, and `floating_control` verifies saved/restored control state.

Sibling files handle binding-identity encoding and provider-execution records. Missing coverage produces an explicit evidence gap; contradictory records fail with an error.

This crate accepts only source-free inputs: it never selects providers, installs artifacts, writes executables, or grants publication, installation, provider, or runtime permissions.

Runtime provision capture reads [`AdmittedRuntimeInput`](../../../../verification/runtime-publication/runtime_input.rs) (authorized artifact, entry, target, boundary list, and scalar applications) without borrowing the executable abstract graph. Stage 02 owns the [entry correspondence check](../../../00_admit/00_admitted-native-inputs-to-abstract-operations/src/abstract_lowering/entry_receiver.rs) before object construction, and this crate consumes the resulting entry binding.

## Physical evidence scope

Physical evidence covers a narrow scope: unoptimized handoffs, exact D29 records for supported intrinsics and checked-body operators, hosted byte I/O and process-exit bindings on Linux x86-64/AArch64 and macOS AArch64, and admitted-provider D41 records for normalized foreign calls. Each surviving physical occurrence has one replayable child tied to its D29 or D41 parent. The scope belongs to artifact identity, while derived evidence does not. Unsupported D29/D41 roles and later optimization phases produce no D32 evidence, though the artifact remains usable; consumers needing final lowering evidence must call `physical_evidence` and reject incomplete derivations.

`RequestedNativeArtifact::emit_admitted` builds the optimized scope `ValidatedOptimizedProjection` via `NativePhysicalEvidenceScope::from_fragment_publication` from the published fragment object and its boundary-application coverage, rejecting artifacts missing that coverage. That scope carries fragment-publication records matched against selected-plan rows for three cases: installed-provider internal calls, structural boundary results, and kernel entries without symbolic imports. `NativePhysicalEvidenceScope::Unavailable` carries no evidence.

Structural boundary and call results carry full aggregate layouts and scalar-reference codecs rather than a single-field `i64` record: `foreign_calls.rs` and `hashing.rs` verify and bind the complete `StructuralTypeDeclaration`, multiplicity, qualifications, projected qualifications, claims, layout, and ABI placement across supported hosted targets, while `mixed_structural_scalar.rs` rejoins arbitrary mixed structural/scalar signatures against admitted emission facts.

### Scalar home identity

[Witness construction](../encoding-and-layout/src/pcc_witness.rs) uses the selected register's definition site to distinguish Psi scalar homes from structural transport. Selection supplies that distinction before allocation. A promoted register keeps its block and slot for native dataflow while its local value ID stays out of the Psi value namespace. The independent verifier checks every published scalar ID.
