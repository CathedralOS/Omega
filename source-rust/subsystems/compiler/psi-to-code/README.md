# Psi to code

The native entry accepts an authorized Psi program, its deployment target and the receiving host's providers and permissions. Source compilation passes its checked publication and target demand in memory. A saved-program request reopens a portable `.psi` file and authorizes it before entering the same driver. [Native entry](psi_to_code.rs) · [Source and saved inputs](driver/inputs/published_application.rs) · [Psi authorization](../psi/artifact/authorization/authorization.rs)

The Rust compiler checks grants for raw-address borrows and mutability upgrades against the source Product and its dependency ceilings. Its saved Psi publication does not carry those grants. When the selected entry or a provider reaches one of these operations, build the original Product with `omega build path/to/build.omg`. A dormant helper permits native emission under the usual saved-program authorization rules.

## Choose a lowering path

Start at the [driver](driver/driver.rs). It admits the program and providers and checks producer authorization before choosing the [machine model](targets/target/src/machine_model.rs). The Psi interpreter takes its runtime provisions before that choice.

- [Register machines](driver/register/mod.rs) use the [body driver](driver/register/compile_body.rs) for target lowering, instruction selection, selected rewrites and register allocation. Follow the [image driver](driver/image/image.rs) for x86-64 and AArch64, the [scalar RISC-V driver](targets/isa-riscv64/README.md) for Linux RV64GC or the [Alpha driver](driver/register/alpha.rs) for a [raw bootstrap tape](targets/isa-alpha/README.md).
- [Stack machines](driver/stack.rs) lower admitted operations to [WebAssembly](targets/wasm/src/lib.rs). This path structures control flow and places operands on the stack or in locals.

## Register pipeline memory and scheduling

The [range scheduler](representations/optimization-records/src/function_ranges.rs) partitions the source roster into contiguous ranges on the invocation's worker pool. The driver joins results in source order, so the first diagnostic is independent of completion order. Target lowering shares immutable layout tables. Each worker owns the mutable layout resolver. Ordinary builds release the abstract graphs after projecting callable and emission facts. Explicit validators retain their original inputs.

[Alpha](driver/register/alpha.rs) and [RISC-V](targets/isa-riscv64/mod.rs) select, optimize and allocate one function at a time. Alpha merges physical instructions before pooling constants. RISC-V merges words and relocation sites, rebases data IDs in first-use order and relaxes branches after the merge. Each range rewinds its typed scratch vector to length zero between functions. Oversized functions can grow the buffer, and the next reset trims retained capacity to 256 KiB.

For immediate deployment, the [publisher](../source-to-psi/pipeline/03_check/07_checked-program-to-psi/README.md) carries the checked module alongside its canonical encoding when dependency admission has already produced the bytes. The [native driver](driver/driver.rs) compacts the image archive after target planning and before hosted selection.

Hosted selection collects caller ranges, dispatch proofs and call summaries before streaming. Each worker keeps its selection, rewrite, allocation and encoding scratch across waves. With interprocedural register allocation enabled, each wave waits for the clobber sets of its callees. The [body driver](driver/register/compile_body.rs) divides each wave by operation count and joins the results in machine order within the wave. It releases the heavy intermediate rows after each function and publishes the compact projections in canonical order. After the final wave, the driver releases worker storage before object assembly.

Hosted encoding reuses the byte and address buffers for the next function. An audit keeps each function's own encoding, including only the footprints its rows reference. Installed callbacks wait for the frames of the handlers they depend on.

## Follow a compilation

On Linux x86-64, preparing a fixed activation measures the worker's frames, reachable calls and entry adapter. Its two saved contexts, job, result and stack must fit inside the caller's byte view. A rejected preparation returns the job and the original view. [Fixed activation layout](pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/entry-planning/src/fixed_activation/fixed_activation.rs)

Stepping enters the selected worker or continues its parked call. A park hands control back to the caller. A matching typed reply writes the answer into the suspended call, which continues on the next step. The worker's ordinary return delivers its result and restores custody of the original byte view. The native object links each step to its selected worker in the same text section. [Stack transfer](pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/encoding/entries/fixed_activation/fixed_activation.rs) · [Object linkage](pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/objects/body_object/fixed_activations.rs)

| Work | Owner |
| --- | --- |
| Admit the exact program, entry and provider demand | [Stage 01](pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/bind_target_program.rs) receives the authorized artifact, [provider installation](representations/admitted-native-inputs/host-providers/src/lib.rs), and [provider demand](representations/admitted-native-inputs/provider-demand/src/lib.rs), verifies the authorization matches the demanded artifact, and binds the [published entry and its calling contracts](pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/published_application/published_application.rs) to the selected target and reachable bodies through one sealed `bind` entry. Both `--check` and execution check the assembly catalog target of every body the image needs. This includes the functions named by dynamic dispatch tables. Each populated table slot stores a relocated function address even if the entry never invokes the slot. Its [provider selection](pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/native_execution/provider_bindings.rs) matches the reachable requirements to providers and checks competing external bindings for both programs and exports. |
| Prepare the target inputs | [Target preparation](driver/inputs/inputs.rs) checks the retained publication, private entry memory and scalar inputs. Build and the interpreter use the same [scalar input checks](../psi/execution-inputs/scalar-applications/scalar_applications.rs). |
| Lower one selected body | [Stage 02](pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/abstract_lowering/lower_program.rs) lowers checked Psi to abstract operations and admits providers and entry settlements through one sealed `lower` entry. The [body driver](driver/register/compile_body.rs) coordinates stages 04–15 for the entry and its private callables, from target lowering through object construction. |
| Complete the requested product | The [program driver](driver/driver.rs) returns the interpreter’s provisions at runtime admission. An image request [collects the required bodies](driver/image/image.rs) and [stage 15](pipeline/03_emit/04_bound-framed-machine-to-image/) publishes the finished image. [Entry signature and storage contract](representations/program-entry-contracts/program_entry.rs) · [Target arrival ABI](targets/calling-conventions/src/process_entry.rs) |
| Verify an emitted object | An [explicit stage validator](verification/stage_validators.rs) requests originals from the emission and gives them to [published-object verification](verification/published-objects/). Its checks compare the root and private callable objects against their retained stage inputs before the caller releases the image. |

The driver [screens synchronization rows](driver/synchronization.rs) for
every input before producing images, test cohorts or interpreter provisions.
Each component is screened before cache reuse or lowering. Resolved
[builtins](verification/provider-admission/admit_providers.rs) that can
introduce worker activation, interrupts or Wasm wait/notify operations
are refused. Wasm emission requires the same driver admission as other
native images. These checks cover the Psi input and selected builtins.
Machine-code correspondence and external provider behavior remain
separate obligations.

The public standalone program file is the portable `.psi` artifact. The historical `OMGNTI41` record captured a native realization proposal for a particular artifact and target. Its reader and writer are retained in [the native derivation archive](https://github.com/CathedralOS/Omega/tree/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/source-rust/subsystems/compiler/psi-to-native/native-derivation-record). [Portable Psi encoding](../psi/artifact/wire/encoding.md)

When Psi runs a caller-owned worker, target preparation retains its selected body, its callees and the storage of its execution owner. Provider admission checks the authority of that body and records the sealed operations the interpreter implements. Image requests must also supply a physical implementation for those operations. [Worker selection](representations/target-bound-program/execution_preparation.rs) · [Provider admission](verification/provider-admission/admit_providers.rs)

The image driver plans reachable private callables and emits callback thunks. Runtime admission prepares target ABI adapters for foreign calls. [Callback thunks](driver/image/callback_thunks/callback_thunks.rs) · [Foreign adapters](driver/runtime/foreign_adapters.rs) · [Interpreter provisions](driver/runtime/runtime.rs)

## Where code belongs

| Code | Owner |
| --- | --- |
| Transformation of an issued program form | The numbered stage under [pipeline/](pipeline/). |
| Coordination of several transformations | The [program driver](driver/driver.rs) coordinates input admission, body compilation and the requested image or runtime product. The [body driver](driver/register/compile_body.rs) passes the body issued by instruction selection to `optimize_selected_instructions` before register allocation. |
| Program records exchanged by stages | The corresponding form under [representations/](representations/). |
| Target descriptions, calling conventions and registers | [targets/](targets/) |
| Independent checks of provider, installation or emitted object evidence | [verification/](verification/) |
| Implementations held for reference or migration | [Native compiler archive](https://github.com/CathedralOS/Omega/tree/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/source-rust/subsystems/compiler/psi-to-native) |

ELF, Mach-O and PE writer tests use fixed encoded inputs with known instruction bytes, relocations, register effects and stack use. The boundary check records which production packages can read each stage. [Writer fixtures](pipeline/03_emit/04_bound-framed-machine-to-image/image/src/test_support.rs) · [Stage dependency check](../../../../tools/xtask/boundary/native_stages.omg)

### Running native pipeline tests

Rust keeps stage tests with the crate that implements the transformation. The
[Omega backend build](../../../../source/subsystems/compiler/psi-to-code/build.omg)
registers the matching test groups. Tests import local stage modules from that
package, so a test can exercise several stages without adding a dependency on
the backend itself. Pass the full group path to `--group` from the repository root.

The [Omega body driver](../../../../source/subsystems/compiler/psi-to-code/driver/compile_body_and_observations/compile_body_and_observations.omg)
runs strength reduction before selected rewrites in the parity tests. This path
uses a mutable Psi body. The [Omega emission driver](../../../../source/subsystems/compiler/psi-to-code/driver/psi_to_native.omg)
still passes the original read-only body to allocation.

```sh
omega build --compare-tests --group driver::select_parity::SelectParityTests::run source/subsystems/compiler/psi-to-code/build.omg
```

| Rust test command | Omega test group |
| --- | --- |
| `mbx test -p admitted-native-inputs-to-abstract-operations --lib loop_fusion` | `pipeline::00_admit::00_admitted-native-inputs-to-abstract-operations::tests::LoopFusionTests::run` |
| `mbx test -p target-operations-to-selected-instructions --lib scoped_ranges` | `pipeline::01_select::01_abstract-operations-to-selected-instructions::tests::ScopedRangesTests::run` |
| `mbx test -p selected-instruction-analyses --lib auto_vectorize` | `pipeline::01_select::01_abstract-operations-to-selected-instructions::tests::AutoVecTests::run` |
| `mbx test -p selected-instructions-to-selected-instructions --lib aegraph` | `pipeline::01_select::02_selected-instructions-to-selected-instructions::tests::AegraphV2aWave6Tests::run` |
| `mbx test -p selected-form-encoding-to-resolved-layout --lib post_alloc_opt` | `pipeline::03_emit::04_bound-framed-machine-to-image::tests::PostAllocOptTests::run` |

## Stage map

Each numbered stage, the form it hands on, and what reads that form. Lines are
production Rust outside `tests/` directories, measured on `d75a30117`. Stage 06
changes nothing about the representation. The driver waits for every
body at two points: after stage 04, for the callee closure in
[`plan_callables.rs`](driver/image/plan_callables.rs), and between stage 09's two
phases, for handler measurement and entry planning in
[`object_emission.rs`](driver/image/object_emission.rs).

When a call returns a tagged value, instruction selection and frame planning
check its stored layout against the declared type. Frame planning also checks
that the return address or register fragments write to the selected result area.

Stage 09 runs in two phases because one body's installed-handler stack bound
depends on other bodies. First it frames each body on its own. The driver then
measures every retained installed handler across the whole body roster. Last,
stage 09's [installation binding](pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/entry-planning/src/installation_binding/installation_binding.rs)
checks each body's installation guards against those measurements and issues
the `BoundFunctionBody` and bound entry recipes that stage 11 encodes. Only that
module links the [binding issuer](representations/bound-framed-machine/issuer/issuer.rs),
so stage 11 cannot accept a body or entry that skipped the check.
Stage 09 measures entry CPU effects when it frames the body and composes callback stack demand before encoding. Stage 15 uses the carried effects for entry bridges. Explicit audits can compare them with encoded instructions and check incoming structural parameter locations.


Stage 12 orders the blocks in each function. On x86-64,
`X86ThreadDirectBranches` lets a branch skip a block whose sole instruction
jumps elsewhere. `X86ElideFallthroughJumps` lets execution continue into
the next block when an unconditional jump would land there. Each rule is
selected independently. An audit retains the layout used to check the changes. Stage 13 writes
instructions directly at their framed offsets and places calls and relocations
in the closed text section. An audit retains the original layout and unframed
rows so it can independently check the placed bytes. [Placement](pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/layout/text_placement/place.rs)

| Stage | Lines | Produces | Read by |
| --- | --- | --- | --- |
| [01 target-bound program](pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/bind_target_program.rs) | 9,742 | `PublishedSelection`, `PreparedNativeExecution`, `BoundNativeCallable` (checks authorization matches artifact) | 02 reads target-bound-program; driver runtime, components, callables |
| [02 abstract operations](pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/abstract_lowering/lower_program.rs) | 6,418 | `VerifiedPsiOptimizationInput` | 04 and driver |
| [04 target operations](pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/lower_abstract_body.rs) | 33,812 | `NativeBodyPlan` | 05, driver closure, `TargetOperationCorrespondence` |
| [05 instruction selection](pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/select_instructions.rs) | 47,046 | `SelectedInstructionBody` | 06 only |
| [06 selected rewrites](pipeline/01_select/02_selected-instructions-to-selected-instructions/optimize_selected_instructions.rs) | 26,880 | `SelectedBody` (same form plus completed analyses) | 07 |
| [07 register allocation & post-allocation machine](pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/allocate_registers.rs) | 18,400 | `MachineBody`; optional `RetainedAllocation` and `RetainedPostAllocationMachine` for replay | 09 reads the body; `FixedFrameCorrespondence` reads the retained inputs |
| [09 frame and installation binding](pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/frame_planning/frame_layout/frame_layout.rs) | 10,630 | `PreparedFunctionBody`, then `BoundFunctionBody` | driver entry planning and handler measurement, then 11 |
| [11 encoding](pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/encoding/encode.rs) | 23,475 | `EncodedFunctionBody` and issued entry records | 12 and explicit validation |
| [12 layout](pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/resolve_layout.rs) | 4,396 | `ResolvedFunctionLayout` and resolved entry records | 13 and 14 |
| [13 function placement](pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/layout/text_placement/place.rs) | 10,004 | `FunctionPlacement` (`PlacedFunctionText` and optional `RetainedFrameApplication`) | 14 reads placed text; `FixedFrameCorrespondence` replays retained frame application |
| [14 relocation-free object](pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/objects/body_object/body_object.rs) | 5,776 | `PublishedFunctionObject` and issued entry/bridge objects | 15 reads `published-object` and `native-object`; `FixedFrameCorrespondence` replays stage 14 container construction |
| [15 objects and image](pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/emit_executable_image.rs) | 51,561 | `FinishedNativeImage` | Build publication |

There is no stage 03 or stage 10. Stage 09 binds installations itself (above). Stage 04 receives the abstract program Stage 02 lowered,
unchanged, because a receiving native lowerer does not rerun Psi passes
([Terminal Psi product](../../../../wiki/spec/terminal-psi/product.md#optimization-ordering)). The
native abstract-operations optimizer that used to sit there never ran in the
shipped compiler, since post-Terminal selections refuse every Psi-phase
optimization. It is archived with its validators under
[`_recycling/.../pipeline/03_abstract-operations-to-abstract-operations/`](https://github.com/CathedralOS/Omega/tree/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/source-rust/subsystems/compiler/psi-to-native/pipeline/03_abstract-operations-to-abstract-operations).
Its global value numbering, control-flow cleanup and proof-check elision passes
are kept there to be ported as Psi-to-Psi passes.

Stage 04 seals ordinary entry plans for activation workers and carries structural result layouts. Stage 05 records the instructions it emits for each foreign call, including descriptor guards, scalar arguments, floating controls and result capture. Rewrites renumber those IDs with the call. Stage 09 binds them to frame offsets and physical spans.

## Optimization phases

The [optimization contract](../../../../wiki/spec/build/optimizations.md#exact-selection)
requires each optimization to have one phase owner. It leaves the list of
phases to this compiler. That list is `OptimizationExecutionPhase` in
[`optimization-selections`](../foundation/optimization-selections/optimization_selections.rs). Every
catalog entry has an active executor. See the [research inventory](optimization_inventory.md)
for availability, limits, defaults and authored Build examples.

| Phase | Catalog entries | Stages naming it |
| --- | --- | --- |
| `Psi` | 9 | none; runs before Terminal Psi publication |
| `TargetOperations` | 4 | 00, 04 (rewrites applied in 05) |
| `SelectedLowering` | 32 | 06, 07, 12, 13 |
| `PreAllocation` | 10 | 06, 07 |
| `AllocationRecovery` | 5 | 06, 07, 13 |
| `PostAllocationMachine` | 1 | 08, 13 |
| `FunctionRelativeLayout` | 5 | 12, 13 |

Call inlining and vector promotion run only when a build selects them, as the
`SelectedLowering` entries `SelectedAcyclicCallInlining` and
`SelectedPackedVectorPromotion`. Stage 05 used to run both on every build,
which the contract forbids. Stage 06 now runs them before the pair-rule
literal folds, without starting those folds when no pair rule is selected
([`structural_rewrites.rs`](pipeline/01_select/02_selected-instructions-to-selected-instructions/src/selected_rewrites/structural_rewrites/structural_rewrites.rs)).
[Structural rewrite tests](pipeline/01_select/02_selected-instructions-to-selected-instructions/src/selected_rewrites/structural_rewrites/tests.rs)
check each rewrite's postconditions and repeatability. No part of either rewrite is
legalization. Every hosted target compiled the test fixtures and the
dependency-free samples with both turned off, and x86-64 lowers packed
operations cleanly without promotion. Promotion uses 128-bit packed register
forms, which both x86-64 and AArch64 supply, so either target can run
`SelectedPackedVectorPromotion` when selected.

### Scheduling reductions of call results

A reduction that waits for the last call can keep every earlier return value
live. Select either rule independently in `build.omg` or enable both.

```omega
Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedReductionReassociation);
Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPressureAwareScheduling);
Optimizations::emit_report(@mutable builder.optimizations);
```

Reassociation puts single-use inputs in producer order. Scheduling moves each
ready operation to its earliest legal position. The compiler runs them in
that order regardless of declaration order. It accepts only closed, single-block
reductions of direct unsigned 64-bit call results using XOR, OR, AND or
wrapping addition, multiplication or subtraction. Subtraction keeps its first
operand. A separate checker compares the expression and call sequence before
instruction IDs change. A rewrite also has to preserve or lower both peak
live words and crossings of calls.

The [delayed XOR fixture](pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/pressure_order/positive/delayed/build.omg)
uses the final call second. With scheduling alone, every XOR still waits for
that result. With both rules, the first XOR can follow the second call.
Use `--disable-optimization SelectedReductionReassociation` to reproduce
the first case without editing the fixture.

## Plan identities

Stages 04–14 used to hash their in-memory plans with SHA-256 and hand the
hashes on. Because both sides run in the same compile, these hashes only let
the compiler check its own output, which default compilation does not do. Most
have been removed: records share the plans they were built from through an
`Arc`, and checks compare those plans (pointer first, then structure). A hash
stays only where an explicit validator, a published artifact, a catalog or a
foreign-package boundary reads it; the rows marked "kept for now" are the
in-process digests still left.

| Identity | Readers that matter | Decision |
| --- | --- | --- |
| `RelocationFreeObjectPlanIdentity`, the `OMGTRO` container and `OMGTOM` manifest (stage 14) | own receipts; container decoded only to re-check its own codec under a validator | deleted; structural object checks stay |
| `ResolvedSelectedFormLayoutIdentity`, `TargetFrameLayoutIdentity` (machine-code, 09–13) | receipts; validator compares baseline layout | deleted; carriers share the frame and layout plans and checks compare those plans and the baseline roots |
| Fragment, frame-application and text-section identities, their manifests and the realization manifest identity (machine-code, 13–14) | own receipts; object custody compared between publications | deleted; validators compare the retained text section and selections |
| `PostAllocationMachineIdentity`, `PostAllocationMachineOptimizationCustody` (08–13) | receipts; `FixedFrameCorrespondence` compares retained program | deleted; encodings, layouts, frame plans and exit contracts share the plan and checks compare it; the physical-program digest no longer hashes it |
| `FixedPrecolored*PlanIdentity`, register-homes receipts (06–07) | sibling receipts only | deleted |
| `SelectedInstructionPlanIdentity`, `RetainedPlanPrefix`, effects identities (05–06) | receipts; validators compare retained program | deleted; rewrite receipts, liveness, live-range, effects and recovery plans, the post-allocation manifest and machine plan share `Arc<SelectedInstructionPlan>` and checks compare it; records that already share the machine plan drop their own copy; runtime spill, split, rematerialization and fixed-occurrence ledger rows record only their kind |
| `LivenessIdentity`, `LiveRangeIdentity`, `AllocationLegalityIdentity` and the receipt and manifest digests built on them (06–08) | receipts; the post-allocation manifest digest | deleted, with their per-function digests and the carried-digest cache; legality, spill-choice, fixed-precolored and register-home plans name their program through the shared `selected` plan, and checks compare that plan; custody, completion and recovery receipts and the post-allocation manifest no longer record them, and the post-allocation machine plan drops its copies |
| `OptimizationIdentityBundleIdentity`, `OptimizedAbstractPlanProjectionIdentity`, `PrePhysicalOptimizationManifestIdentity` (04–15) | stage 05–07 custody, the post-allocation manifest, execution facts and the stage 15 physical scope, which only rehashed the unit, selections and budget | deleted; those records carry and compare the unit identity, selection identity and budget directly |
| Rewrite receipt identities (`CopyRemovalIdentity`, `LiteralFoldIdentity`, `FixedViewCopyIdentity`, `PressureRematerializationIdentity` and nine siblings), `SpillChoiceIdentity`, `RecoveryClassificationIdentity`, `SelectedLoweringOptimizationCompletionIdentity`, `PreAllocationOptimizationCompletionIdentity` (06–07) | sibling receipts, the transformation ledger and the post-allocation manifest | deleted; ledger rows record each rewrite by kind; the optimization record and manifest name the program each Omega 04 phase ended with (`selected_lowering_output`, `pre_allocation_output`) |
| `RegisterHomeIdentity`, `PostAllocationOptimizationManifestIdentity`, `AllocatedCalleeSavedRequirementIdentity`, the allocation publication digest (07–13) | custody receipts; machine plan, preservation, frame demands, exit contract and `published-objects` root checks | deleted; the manifest, machine plan, preservation requirements and callee-save storage share `Arc<RegisterHomePlan>` and `Arc<PostAllocationOptimizationManifest>`, and checks compare them; records that already share the machine plan drop their own copies |
| `NonAuthoritativeCalleeSaveStorageIdentity`, `TargetFrameProtocolEncodingIdentity` (09–13) | frame layout and frame-application roots; exit contract frame disposition | deleted; the frame layout shares the requirements and storage plans, the exit contract shares the protocol plan, and frame application is checked against the protocol its source carries |
| `SelectedFormEncodingIdentity`, `WholeFunctionExitContractIdentity` (11–13) | layout, relaxation record, exit requirements and encoded-program context; the contract's own recheck | deleted; those records hold a weak `SelectedFormEncodingHandle` and checks compare it so ordinary placement still releases the encoding before object construction; the footprint interning bucket key stays as a storage key |
| Physical-program digest (`PostAllocationMachineProgram::identity`, 08–13) | stage 09 call origins, installed handlers and body CPU facts; bound encoding subject | kept for now; it no longer hashes the preservation requirements or the allocation publication, which records share and compare |
| `X86BranchRelaxationIdentity`, `X86BranchRelaxationRevisionIdentity` (12–13) | requested relaxation replay | Stage 12 hashes the function rows and records attempts and actions only for an audit. Stage 13 checks the issued layout directly and records the relaxation policy in the exit contract. |
| `OptimizationUnitIdentity` (04) | the unoptimized program record, custody, the post-allocation manifest, execution facts, fact keys | bind the Psi fingerprint, work schedule, entry, target, admitted scalar values, selected machines and boundaries, provider candidates, target geometry, sequence bounds, module attachment and accepted facts. Stage 02 lowers each selected body in Psi order. The seed API also accepts independently constructed functions. It hashes their complete operands once and retains the digest with the read-only graph, so attaching proof facts reuses the same function identity |
| `MachineFunctionIdentity` | sort key in validator replay; program fingerprint plus placement, not a plan hash | keep |
| `MachineEffectCatalogIdentity`, `RegisterConstraintCatalogIdentity`, `TargetRegisterEnvironmentIdentity`, `PhysicalRegisterModelIdentity`, `AllocatorAvailabilityIdentity`, `OptimizationSelectionIdentity` | catalog and target configuration roots compared across stages | keep; they name configuration, not a stage's output |
| `NativeArtifactIdentity` | `native.identity.txt` (`omega run --keep`) | keep; binds emitted bytes, no longer plan hashes |

`NativeArtifactIdentity` already hashes the object, image and text bytes. The
plan hashes it also chained in changed nothing those bytes did not, and
[native emission](../../../../wiki/spec/build/machine_state_evidence.md#native-emission-and-backend-testing)
says artifact identity must not depend on a digest recording a pass. Removing
them changes the identity's value, not the emitted image.

## Reviewing a bootstrap environment assumption

Some early hardware preparation runs before the program publishes its interrupt
handlers. The caller may explicitly assume that no asynchronous NMI, machine
check or physical failure happens during that interval. This is the narrow
platform assumption in [bootstrap safety](../../../../wiki/spec/build/hardware_materialization.md#bootstrap-safety)
and [UEFI handoff](../../../../wiki/spec/build/uefi_entry.md#hardware-preparation-and-reporting).
It does not establish CPU configuration, masked ordinary interrupts, exclusive
storage, mappings, stack capacity or absence of software faults.

The V1 project API showed the exact identities without compiling a separate
program. On an already accepted package, use the
V1 review example (archived with its orchestration crate):

```sh
mbx run -p orchestration --example installation_assumption_review -- inspect path/main.omg uefi_x86_64 build/boot-review
cat build/boot-review/catalog.txt
```

In a build of that revision, this runs ordinary project discovery, the Build and Terminal Psi production.
The catalog names the selected entry, the advertised private entries and every
retained installation operation with the declaration that owns it.
`terminal.psi` is the actual canonical artifact. Choose the entry and
installation from this catalog, not from another compilation's numeric IDs. A
name is shown for review only; it never selects or authorizes the operation.

Write and review an environment description recording the exact
loader or emulator, CPU configuration, launch arguments, injection policy and
the assumptions accepted. Keep its bytes with the resulting image. QEMU can fix its CPU and delivery settings, including whether the harness
injects NMI before publication, but cannot rule out spontaneous machine checks
or physical failures; those stay explicit assumptions.
Then create and inspect the record, substituting the two reviewed numeric IDs:

```sh
mbx run -p orchestration --example installation_assumption_review -- accept-bootstrap build/boot-review/terminal.psi uefi_x86_64 ENTRY_ID INSTALLATION_ID environment.md 'reviewer and launch owner' build/bootstrap-assumptions.bin
mbx run -p orchestration --example installation_assumption_review -- show build/bootstrap-assumptions.bin
omega --target uefi_x86_64 --bootstrap-assumptions build/bootstrap-assumptions.bin --report-file build/boot-report.txt path/main.omg
```

`accept-bootstrap` or `accept-interrupt-delivery` hashes the actual description and keeps its source/caller provenance;
it does not observe hardware or prove the assumption. Native admission checks
the record against the Terminal identity, target, advertised entry, selected
call closure, installation and publication endpoint. A changed program needs a
new review. A missing record, wrong target, unrelated entry or wrong
installation refuses. A two-target request splits its supplied rows before
native admission; neither target uses the other's assumptions.

The [installation conditions](verification/installation-admission/conditions/src/review.rs) library
encodes and decodes reviewed bootstrap and interrupt-delivery records with
`encode_installation_assumptions` and `decode_installation_assumptions`.
The CLI passes these rows to source builds through the corresponding assumption file options.
The ordinary `NativeCompileRequest` receives the reviewed rows for its deployment alongside the package permissions.
The sealed installation scope keeps the requirement, replaying a private entry
checks the parent's exact row again, and the native artifact identity includes
it. `ObjectArtifact::installation_environment_assumptions` exposes the
conditions for later review. No target, and no missing permission policy,
supplies this assumption silently.

Passing these records in does not by itself give a complete interrupt floor.
Multiple-entry guards, asynchronous stack bounds, publication ordering and
fatal termination still need their own native and CPU evidence.

For a fatal exception floor, review a separate installed-delivery condition.
It applies while the named Scope is installed, not during bootstrap. The
environment description must name one execution context,
ordinary IRQ routing outside vectors 0–31, true NMI/MCE delivery, and absence of
guest debug injection, tracing and active hardware breakpoints. A host debugger
pause is not an exception injected into the guest. NMI/MCE are not assumed
absent; native stack composition and software-fault checks are separate
requirements.

```sh
mbx run -p orchestration --example installation_assumption_review -- accept-interrupt-delivery build/boot-review/terminal.psi uefi_x86_64 ENTRY_ID INSTALLATION_ID environment.md 'reviewer and launch owner' build/interrupt-delivery.bin
mbx run -p orchestration --example installation_assumption_review -- show build/interrupt-delivery.bin
omega --target uefi_x86_64 --bootstrap-assumptions build/bootstrap-assumptions.bin --interrupt-delivery-assumptions build/interrupt-delivery.bin --report-file build/boot-report.txt path/main.omg
```

The two records carry different condition tags, so neither can satisfy the
other's requirement. A request without these inputs gets no such assumptions,
and the compile report lists both conditions with their exact
program, target, entry, installation and reviewed-description identities.
