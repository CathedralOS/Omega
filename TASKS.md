# Tasks

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair and the [release matrix](wiki/drafts/reference/rust_compiler_completion.md#release-matrix) for release qualification. Start with the assigned program and its expected result. Delete a completed item when its outcome is verified.

Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations. [Code repair concerns](OWNER_CODE_CONCERNS.md) track structural defects.

## Priority (human-set only)

- **LOWERED-FORM-CHECKER.** Highest priority by owner ruling. Finish the [lowered-form checker](wiki/drafts/designs/check_on_lowered_form.md) for the accepted language. Every valid program must reach publication with its obligations proved, and an invalid program must be refused at the responsible obligation. [Checker entry](source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/src/verdict/verdict.rs)

- **STATIC-MACHINE-MIGRATION.** (covers **NAMED-IMPLEMENTATION-CONFORMANCE-MIGRATION**, **TRAIT-IMPLEMENTATION-SOURCE-MIGRATION**) Finish static machines, implementations and `dropped by`.
  - On `linux_arm64` and `windows_arm64`, run all six families under `samples/cli/facts/core/`: `positional_implementation_binder`, `open_const_implementation`, `open_record_const_implementation`, `named_conformance_dispatch`, `generic_calling_policy`, and `domain_selected_cleanup`. Use `mbx xtask sample-gate --filter <family-path>` on each matching host. Record native/Psi agreement for each positive and the specified diagnostic for each negative.
  - Investigate the [1,800-second package-review timeouts](https://github.com/CathedralOS/Omega/pull/8234) for `generic_calling_policy` and its `const_name` project on Linux x86-64. Re-run each with `mbx xtask sample-gate --jobs 1 --exact --filter <project-path>` and compare with the [earlier full Linux run](https://github.com/CathedralOS/Omega/pull/8139).
  - Finish `generic_calling_policy` on Windows x86-64 and macOS x86-64. On macOS x86-64, [the previous run](https://github.com/CathedralOS/Omega/pull/7893) left 21 of 33 cases outstanding.
  - Run `domain_selected_cleanup` on macOS ARM64. For the Windows x86-64 open-const and cleanup families and the macOS ARM64 named-dispatch family, match the older run records to the current target-body pair and negative diagnostics. Run the cases those records do not cover.

## Lowering, checker, and data-flow

- **NEGATIVE-TWIN-REASONS.** (covers **REQUIRES-UNIFICATION**) Make each maintained negative program reach its pinned obligation and reject there. Start with a failing positive/negative pair and preserve its input difference and expected diagnostic.

## Immediate product closure

- **BLAKE3-COMMITMENTS.** Migrate Omega-owned structural and content commitments (compiler, Psi/native identities, package keys, `omega.lock`, `OMEGA_HOST_PACKAGE_LOCK_BLAKE3`, `ocreq`, and `core::blake3`) from SHA-256 to 256-bit BLAKE3 per [`blake3-structural-commitments`](wiki/spec/resources/authority.md#evidence-identity-and-reports) and [compiler request](wiki/spec/build/compiler_request.md#shared-package-identity). Keep SHA-256 only where external platforms require it (such as macOS Mach-O `LC_CODE_SIGNATURE` and historical bootstrap manifests).

- **UEFI-PHYSICAL-ENTRY.** Implement `uefi_x86_64::PhysicalEntry` (mutually exclusive with `uefi_x86_64::ProgramEntry`) and the minimal three-state linear `EfiBootSession` (`Active`, `ExitRetry`, `Exited`) plus `EfiReturn::PreExitReturn` per [UEFI entry and firmware handoff](wiki/spec/build/uefi_entry.md#physical-arrival-and-semantic-roots) and [target slots](wiki/spec/build/entry_roots.md#slots). Use `SystemTable.boot_services` as the concrete test case for expressing foreign data-pointer field projection under [provider-owned views](wiki/spec/build/foreign_storage.md#provider-owned-views-and-completion) before deciding whether any new native binding form is needed.

- **SAMPLE-CORPUS.** (covers **CANARY-CORPUS**, **SQUALR-HEADLESS**, **MACOS-APPLICATION-PUBLICATION**) Run the release programs, [Squalr](samples/apps/README.md) and [macOS application bundles](wiki/spec/build/macos_application.md) under the [release matrix](wiki/drafts/reference/rust_compiler_completion.md#release-matrix).
  - Build [Hollow](samples/gui/dungeon_crawler/README.md) on Windows x86-64. With the game window focused, capture the player’s position or framebuffer pixels before and after a movement key and verify that they change. [Earlier Windows build and desktop checks](https://github.com/CathedralOS/Omega/pull/7785)

## Rust compiler release closure

- **WINDOWS-ARM64-TARGET.** The owner ruled on 2026-11-23 that `windows_arm64` (Windows on AArch64, PE/COFF) is the fifth hosted target. Make the compiler produce working Windows ARM64 programs by generalizing the existing AArch64 ([target-aarch64](source-rust/subsystems/compiler/psi-to-native/targets/target-aarch64)) and Windows PE ([image-pe](source-rust/subsystems/compiler/psi-to-native/pipeline/15_objects-to-image/image-pe)) mechanisms, not by copying them. Follow [calling plans](wiki/spec/build/calling_plans.md), [entry roots](wiki/spec/build/entry_roots.md), [provider selection](wiki/spec/build/provider_selection.md#build-owned-target-selection) and [foreign bindings](wiki/spec/build/foreign_bindings.md).
  - Remaining acceptance: on a real `windows_arm64` host, run the native programs and compare termination, stdout and stderr with Psi. Cross-target bytes do not replace this run.

- **RC-RELEASE-RECORD-AND-CLOSURE.** (covers **RC-BUILD-AND-PACKAGES**, **MACOS-X64-HOST-PROFILE**) Close all six [release gates](wiki/drafts/reference/rust_compiler_completion.md#release-matrix) on one revision across `linux_x86_64`, `linux_arm64`, `macos_arm64`, `macos_x86_64`, `windows_x86_64` and `windows_arm64`. Keep lock, closure, target and acceptance isolated per root. Exercise the [public CLI](wiki/spec/build/command_line.md).
  - Establish repository, source semantics, Build and packages, native matrix, diagnostics and representative programs independently. Record expected outputs, intended rejection reasons and matching-host native runs. Include saved-Psi consumption after the producer exits. A gate with missing coverage stays open.
  - In the unfiltered six-host run, group failures by the first stage that loses the required fact. Check that forwarding a callback result preserves its relation to the same borrowed input and rejects a claim about an independent borrow. Check that taking, refilling and swapping a placed linear field preserves the displaced resources and rejects a second take before refill. If the selected programs omit a positive case or its intended rejection, keep source semantics open and record the missing case.
