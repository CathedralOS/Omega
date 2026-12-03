# Tasks

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair and the [release matrix](wiki/drafts/reference/rust_compiler_completion.md#release-matrix) for release qualification. Start with the assigned program and its expected result. Delete a completed item when its outcome is verified.

Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations. [Code repair concerns](OWNER_CODE_CONCERNS.md) track structural defects.

## Priority (human-set only)

- **LOWERED-FORM-CHECKER.** Highest priority by owner ruling. Finish the [lowered-form checker](wiki/drafts/designs/check_on_lowered_form.md) for the accepted language. Every valid program must reach publication with its obligations proved, and an invalid program must be refused at the responsible obligation. [Checker entry](source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/src/verdict/verdict.rs)

- **STATIC-MACHINE-MIGRATION.** (covers **NAMED-IMPLEMENTATION-CONFORMANCE-MIGRATION**, **TRAIT-IMPLEMENTATION-SOURCE-MIGRATION**) Finish static machines, implementations and `dropped by`.
  - Qualify `positional_implementation_binder`/`open_const_implementation`/`open_record_const_implementation`/`named_conformance_dispatch`/`generic_calling_policy`/`domain_selected_cleanup` on all hosts.

## Lowering, checker, and data-flow

- **NEGATIVE-TWIN-REASONS.** (covers **REQUIRES-UNIFICATION**) Make each maintained negative program reach its pinned obligation and reject there. Start with a failing positive/negative pair and preserve its input difference and expected diagnostic.

## Immediate product closure

- **ENTRY-TABLE-PROVENANCE.** Extend [native function-field verification](source-rust/subsystems/compiler/psi-to-native/verification/native-bindings/function_field.rs) to admit table provenance from a physical entry, handoff or foreign export under the [function-table contract](wiki/spec/build/foreign_bindings.md#function-table-bindings). Exercise a startup-supplied table forwarded to a helper and admission from saved Psi. Reject a lookalike table, a field without the promised signature, and a call missing the operation’s authority. Preserve the admitted import and syscall routes.

- **FIXED-LAYOUT-PLACEMENT.** Implement [tagged and untagged placements](wiki/spec/layouts/plans.md#tagged-and-untagged-overlays) and the [named case and payload selectors](wiki/spec/language/reflection.md#typed-declaration-selectors). Carry the selected tag and actual overlapping regions through reads, writes and loans. Exercise unknown tags, inactive payloads, aliasing writes and conflicting exclusive borrows. Lower authored `Bits` from an executing layout policy into Psi and exercise full declared field-width coverage through the CLI: reject three source bits for a `u8` constrained to 0 through 7, accept them for `u3`, and accept all eight for the constrained `u8`. Carry explicit [lifetime arguments](wiki/spec/language/lifetimes.md#binders-and-source-applications) through Product member selection. In a Build helper with a `'source` binder, `case_of(|outcomes|::Outcome::<'source>::Ready)` must preserve the supplying binder in its owner application and `field(|outcomes|::Outcome::<'source>::Ready::value)` must describe the payload type at that binder. Product owner formation currently rejects the written lifetime tuple.
- **INTEGERAT-MIGRATION.** Migrate narrowed fixed-layout fields to explicit storage types and checked conversions under the [placement rules](wiki/spec/layouts/plans.md#placement-vocabulary). Preserve fit failures, signed readback, adjacent bytes and applicable ABI/materialization checks. Retire `FieldPlan::IntegerAt` and its compiler paths after migrating consumers and regression coverage.

- **SAMPLE-CORPUS.** (covers **CANARY-CORPUS**, **SQUALR-HEADLESS**, **MACOS-APPLICATION-PUBLICATION**) Run the release programs, [Squalr](samples/apps/README.md) and [macOS application bundles](wiki/spec/build/macos_application.md) under the [release matrix](wiki/drafts/reference/rust_compiler_completion.md#release-matrix).
  - Build [Hollow](samples/gui/dungeon_crawler/README.md) on Windows x86-64. With the game window focused, capture the player’s position or framebuffer pixels before and after a movement key and verify that they change. [Earlier Windows build and desktop checks](https://github.com/CathedralOS/Omega/pull/7785)

## Rust compiler release closure

- **WINDOWS-ARM64-TARGET.** The owner ruled on 2026-11-23 that `windows_arm64` (Windows on AArch64, PE/COFF) is the fifth hosted target. Make the compiler produce working Windows ARM64 programs by generalizing the existing AArch64 ([target-aarch64](source-rust/subsystems/compiler/psi-to-native/targets/target-aarch64)) and Windows PE ([image-pe](source-rust/subsystems/compiler/psi-to-native/pipeline/15_objects-to-image/image-pe)) mechanisms, not by copying them. Follow [calling plans](wiki/spec/build/calling_plans.md), [entry roots](wiki/spec/build/entry_roots.md), [provider selection](wiki/spec/build/provider_selection.md#build-owned-target-selection) and [foreign bindings](wiki/spec/build/foreign_bindings.md).
  - Remaining acceptance: on a real `windows_arm64` host, run the native programs and compare termination, stdout and stderr with Psi. Cross-target bytes do not replace this run.

- **RC-RELEASE-RECORD-AND-CLOSURE.** (covers **RC-BUILD-AND-PACKAGES**, **MACOS-X64-HOST-PROFILE**) Close all six [release gates](wiki/drafts/reference/rust_compiler_completion.md#release-matrix) on one revision across `linux_x86_64`, `linux_arm64`, `macos_arm64`, `macos_x86_64`, `windows_x86_64` and `windows_arm64`. Keep lock, closure, target and acceptance isolated per root. Exercise the [public CLI](wiki/spec/build/command_line.md).
  - Establish repository, source semantics, Build and packages, native matrix, diagnostics and representative programs independently. Record expected outputs, intended rejection reasons and matching-host native runs. Include saved-Psi consumption after the producer exits. A gate with missing coverage stays open.
  - In the unfiltered six-host run, group failures by the first stage that loses the required fact. Check that forwarding a callback result preserves its relation to the same borrowed input and rejects a claim about an independent borrow. Check that taking, refilling and swapping a placed linear field preserves the displaced resources and rejects a second take before refill. If the selected programs omit a positive case or its intended rejection, keep source semantics open and record the missing case.
