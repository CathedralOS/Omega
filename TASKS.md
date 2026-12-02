# Tasks

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair and the [release matrix](wiki/drafts/reference/rust_compiler_completion.md#release-matrix) for release qualification. Start with the assigned program and its expected result. Delete a completed item when its outcome is verified.

Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations. [Code repair concerns](OWNER_CODE_CONCERNS.md) track structural defects.

## Priority (human-set only)

- **LOWERED-FORM-CHECKER.** Highest priority by owner ruling. Finish the [lowered-form checker](wiki/drafts/designs/check_on_lowered_form.md) for the accepted language. Every valid program must reach publication with its obligations proved, and an invalid program must be refused at the responsible obligation. [Checker entry](source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/src/verdict.rs)

  - Verify actual keyboard input on a Windows x86-64 desktop changes the [Hollow](samples/gui/dungeon_crawler/README.md) framebuffer. The [Windows run](https://github.com/CathedralOS/Omega/pull/6499) confirmed the native window, representative pixels, close event, and native/Psi campaign output. Capture the player's position or pixels before and after a movement key while the window has focus.

- **STATIC-MACHINE-MIGRATION.** (covers **NAMED-IMPLEMENTATION-CONFORMANCE-MIGRATION**, **TRAIT-IMPLEMENTATION-SOURCE-MIGRATION**) Finish static machines, implementations, `dropped by` and [callback reach](wiki/drafts/designs/deferred_callback_reach.md).
  - Finish const-expression closure, package projection, and applied generic implementation arguments (including record const parameters).
  - Qualify `positional_implementation_binder`/`open_const_implementation`/`open_record_const_implementation`/`named_conformance_dispatch`/`generic_calling_policy`/`domain_selected_cleanup` on all hosts.

## Lowering, checker, and data-flow


- **MUTABLE-OMISSION-WINDOWS.** Implement the 2026-12-02 owner ruling amending [`explicit-zero-field-omission`](wiki/spec/language/data_and_literals.md#explicit-field-omission) and [invariant windows](wiki/spec/language/dependent_values.md#invariant-windows): initializing a `let mutable` local (or mutable place) with `..` zero-initializes omitted fields that have a zero representation (opening an invariant window if zero violates `requires`) and leaves non-zeroable omitted fields (such as borrows, callables, or authorities) as uninitialized ownership holes until later writes close them before observation, borrowing, return, or disposal. Failed initial establishment cleans up only the fields that were actually established. Pin positive/negative twins for predicate-gated fields and non-zeroable borrow fields: `let mutable` closed by subsequent writes must compile and run (native/Psi agreement), while immutable `let`, reads/borrows before the window or hole closes, and unclosed windows/holes must reject at the responsible obligation.

- **PLACED-RESIDENT-TRANSFER-CUSTODY.** Carry the established field occupancy and value claims of a provider-backed [`Extent::Resident<P, T>`](wiki/spec/resources/access.md#projected-events) through stable take, refill and swap. The ordinary RAM [linear-field and region controls](source-rust/application/tests/contracts/placed_stable_transfers.rs) exercise these transitions on a known lender. In the [resident lifecycle fixture](source-rust/application/tests/contracts/domain_access_field_observations.rs), granting `take` on `Word::value` and replacing the read of `view.value` with `|layout|::take::<|layout|::Accessor<u64>, u64>(@mutable view.value)` currently refuses with “a stable field transfer has no exact live backing correspondence.” For a provider-backed resident, demonstrate that the displaced resource keeps its original claims across reborrows and saved Psi, that a second take of the vacant field fails, and that the replacement is present when the extent returns.

- **NEGATIVE-TWIN-REASONS.** (covers **REQUIRES-UNIFICATION**) Make each maintained negative program reach its pinned obligation and reject there. Start with a failing positive/negative pair and preserve its input difference and expected diagnostic.

- **OPTIMIZATION-SELECTION-CLEANUP.** Drop the `V1` suffix from all backend optimization rule names and delete the unused `OMGOPT\0\0` selection wire codec (`SELECTION_ENCODING_VERSION`, `encode`, `decode`, `SelectionDecodeError`, and its codec-version tests) in [optimization-selections](source-rust/subsystems/compiler/foundation/optimization-selections/src/lib.rs) and [rules.md](source-rust/subsystems/compiler/foundation/optimization-selections/rules.md). Keep one stable canonical name per optimization (upgrading passes in place) and represent in-process backend selections as a plain canonical set without versioned wire serialization. Acceptance: no optimization rule name ends in `V1`, `OMGOPT\0\0` and `SELECTION_ENCODING_VERSION` / `SelectionDecodeError` are deleted from `optimization-selections`, and affected compiler tests pass.

## Immediate product closure

- **MATRIX-LAYOUT-SAMPLE.** Move the rank-two strided matrix helpers from [core](source/library/core/matrix_layout.omg) into the [NF01 scientific sample](samples/cli/scientific/w100/nf01_shape_layout_contract/). Update its read-only, mutable, and invalid-control consumers, preserve their expected results and bounds diagnostic, and remove the core module.

- **SAMPLE-CORPUS.** (covers **CANARY-CORPUS**, **SQUALR-HEADLESS**, **MACOS-APPLICATION-PUBLICATION**) Run the release programs, [Squalr](samples/apps/README.md) and [macOS application bundles](wiki/spec/build/macos_application.md) under the [release matrix](wiki/drafts/reference/rust_compiler_completion.md#release-matrix).

## Rust compiler release closure

- **WINDOWS-ARM64-TARGET.** The owner ruled on 2026-11-23 that `windows_arm64` (Windows on AArch64, PE/COFF) is the fifth hosted target. Make the compiler produce working Windows ARM64 programs by generalizing the existing AArch64 ([target-aarch64](source-rust/subsystems/compiler/psi-to-native/targets/target-aarch64)) and Windows PE ([image-pe](source-rust/subsystems/compiler/psi-to-native/pipeline/15_objects-to-image/image-pe)) mechanisms, not by copying them. Follow [calling plans](wiki/spec/build/calling_plans.md), [entry roots](wiki/spec/build/entry_roots.md), [provider selection](wiki/spec/build/provider_selection.md#build-owned-target-selection) and [foreign bindings](wiki/spec/build/foreign_bindings.md).
  - Remaining acceptance: on a real `windows_arm64` host, run the native programs and compare termination, stdout and stderr with Psi. Cross-target bytes do not replace this run.

- **RC-RELEASE-RECORD-AND-CLOSURE.** (covers **RC-BUILD-AND-PACKAGES**, **MACOS-X64-HOST-PROFILE**) Close all six [release gates](wiki/drafts/reference/rust_compiler_completion.md#release-matrix) on one revision across `linux_x86_64`, `linux_arm64`, `macos_arm64`, `macos_x86_64`, `windows_x86_64` and `windows_arm64`. Keep lock, closure, target and acceptance isolated per root. Exercise the [public CLI](wiki/spec/build/command_line.md).
  - Establish repository, source semantics, Build and packages, native matrix, diagnostics and representative programs independently. Record expected outputs, intended rejection reasons and matching-host native runs. Include saved-Psi consumption after the producer exits. A gate with missing coverage stays open.
  - In the unfiltered six-host run, group failures by the first stage that loses the required fact. Check that forwarding a callback result preserves its relation to the same borrowed input and rejects a claim about an independent borrow. Check that taking, refilling and swapping a placed linear field preserves the displaced resources and rejects a second take before refill. If the selected programs omit a positive case or its intended rejection, keep source semantics open and record the missing case.
