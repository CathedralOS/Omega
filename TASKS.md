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

- **ATOMIC-PUBLICATION-SEQUENCES.** Specify when a reader can rely on a publication through an intervening atomic operation. A producer writes a payload and stores 1 to a flag with `Publish`. A second participant changes 1 to 2 with a `NoOrdering` read-modify-write. A third loads 2 with `Receive`. Record the [pending owner ruling](OWNER_QUESTIONS.md#atomic-publication-sequences) for that execution and for the variant where the second participant uses a `NoOrdering` atomic store of 2. Check the allowed outcomes against the x86-64 and AArch64 implementations. [Atomic ordering rules](wiki/spec/language/concurrency.md#fences-and-participants) · [Compiler coverage](source-rust/subsystems/compiler/foundation/language-core/atomic_operations.md)

- **NEGATIVE-TWIN-REASONS.** (covers **REQUIRES-UNIFICATION**) Make each maintained negative program reach its pinned obligation and reject there. Start with a failing positive/negative pair and preserve its input difference and expected diagnostic.

## Immediate product closure

- **SELFHOST-SAMPLE-VERDICTS.** Make the Omega-written compiler reject the same invalid projects as the Rust sample gate for the expected reasons. The audit at `86090d7` found 56 confirmed disagreements across 29 fixture families. Reproduce ordinary source checks with the [nominal type owner](samples/cli/facts/extended/nominal_declaration_owner) and [domain carrier](samples/cli/facts/core/domain_carrier_identity) twins. Reproduce Build checks with the [required output path](samples/cli/facts/extended/required_output_path) twins. Run each valid partner alongside its negative and compare the first diagnostic with the fixture expectation. [The audit](https://github.com/CathedralOS/Omega/pull/8468) records the 57 accepted paths and the Rust result for each.

- **SELFHOST-LINUX-EMISSION-STORAGE.** Make `omega build --target linux_x86_64 source/application/build.omg` publish a runnable Omega-written compiler. At [#8405](https://github.com/CathedralOS/Omega/pull/8405) the full product passes source checking and publishes Psi. The native entry needs 14,903,528 bytes of stack on its deepest call path. Linux supplies 8,388,608 bytes, including 65,536 reserved for loader and host calls. The streaming build currently puts its 10 MiB code buffer in a local in [cli_live.omg](source/application/cli_live.omg). Preserve the supported emission capacity and the checked stack bound. Verify the resulting Linux compiler can run `batch-check` and build and run `samples/cli/arithmetic/led_mixer`.

- **WINDOWS-PROGRAM-LAUNCH-STATUS.** Preserve the full `u32` exit status of a tool launched by a Build on Windows. Exercise the same granted tool in two modes on a Windows host. One mode exits normally with `0xC0000005` and must yield `Exited(0xC0000005)`. The other mode terminates with an unhandled access violation carrying the same code and must yield `AbnormalExit`. [Launch completion](wiki/spec/build/program_launch.md#completion) · [Windows launcher tests](source-rust/subsystems/compiler/build/evaluation/authority/program/tests/confined.rs)

- **SAMPLE-CORPUS.** (covers **CANARY-CORPUS**, **SQUALR-HEADLESS**, **MACOS-APPLICATION-PUBLICATION**) Run the release programs, [Squalr](samples/apps/README.md) and [macOS application bundles](wiki/spec/build/macos_application.md) under the [release matrix](wiki/drafts/reference/rust_compiler_completion.md#release-matrix).
  - Build [Hollow](samples/gui/dungeon_crawler/README.md) on Windows x86-64. With the game window focused, capture the player’s position or framebuffer pixels before and after a movement key and verify that they change. [Earlier Windows build and desktop checks](https://github.com/CathedralOS/Omega/pull/7785)

- **FREESTANDING-TABLE-VIEWS.** Implement the ratified [freestanding table views](wiki/spec/build/foreign_storage.md#freestanding-table-views) and [UEFI handoff](wiki/spec/build/uefi_entry.md) contracts without `PointerFieldBinding`, target builtins, or `Unsafe` in `system`.
  - Extend `check_table_issuers` in [function_field.rs](source-rust/subsystems/compiler/psi-to-native/verification/native-bindings/function_field.rs) to admit `FunctionFieldBinding` table views produced by `|access|::view_extent` over an `Extent in Granted` whose issuer traces back to an admitted external, entry, or firmware table supplier, with positive and negative twin tests proving unrelated extents and arbitrary records still reject.
  - Implement domain-gated `Extent in Granted` + `|access|::view_extent` table-view routes for `EfiSystemTable` embedded pointers (`boot_services`, `console_out`, `runtime_services`) in `source/library/system/targets/uefi_x86_64/`.
  - Enforce non-bypassable `EfiBootSession` (`Active`/`ExitRetry` -> `BootServicesExited`) with a private `ExitBootServices` `FunctionFieldBinding` leaf and the checked `GetMemoryMap` -> `EfiMemoryMapSnapshot` -> `ExitBootServices` -> `BootServicesExited` -> post-exit RAM `Extent in Granted` chain in `source/library/system/targets/uefi_x86_64/`.
  - Model `EfiSystemTable` and `EfiRuntimeServicesTable` (`EfiRuntimeServicesData`) survival across `ExitBootServices` up to the one-shot linear `RuntimeServices::SetVirtualAddressMap` phase boundary, and verify an end-to-end `uefi_x86_64::PhysicalEntry` image invoking `UefiBootServices` through `view_extent` views.

- **CONTENT-CAST-AUTHORITY.** Enforce the ratified [content custody](wiki/spec/resources/content_custody.md#source-conservation-contracts) and [external roots](wiki/spec/resources/authority.md#external-roots-and-issuance) rule that every content-bearing qualification is authority and ordinary `as +D` casts never mint fresh root content.
  - Make the lowered-form checker reject root-forming content casts with a verdict (`fresh content needs an authorized introduction`) instead of an internal checker defect.
  - Update the five facts families (`address_count_partition`, `borrowed_content_partition`, `content_interval_adjacency`, `content_reunion`, `finite_family_owned_field`) to obtain their content root from an admitted provider or installed entry parameter rather than casting a bare local record.

- **PROPOSITION-SURFACE-RETIREMENT.** Enforce the ratified retirement of formula-less and `evidence`-carrying `proposition` declarations in [mathematical bindings](wiki/spec/proofs/mathematical_bindings.md#scope).
  - Reject formula-less `proposition` declarations and `proposition ... evidence ...` declarations with named evidence outputs in the parser, and keep assembly effects (`port_written`, etc.) as compiler-known `core` declarations with no authored `proposition` syntax for other packages.
  - Rewrite `named_proposition_roster`, `plural_named_witnesses`, `proposition_surface`, `assembly_proposition_labels`, and `outcome_structural_evidence` onto `let` formulas, ordinary constrained records/domains, and generic theorem parameters.

- **BUILD-SERVICE-PRODUCT-OPERAND.** Implement the ratified [product-reference selection](wiki/spec/build/scoped_execution.md#selecting-product-declarations-without-executing-them) and [dependency reach](wiki/spec/packages/staged_inputs.md#dependency-reach) rule giving `Build::service` a designated product operand.
  - Carry `Build::service::<S>(builder)` unresolved until product dependencies are admitted (alongside `select_representation`, `exclude_service`, and `audit_service`) in `language-core` and Build evaluation so one Build can register a dependency and list that dependency's own boundary service in `max_reach`.
  - Update the 40 `opaque_closed_carrier_exchange` programs to name `|producer|::AddressParts` in `producer`'s `max_reach` ceiling.

- **ASM-LOOP-RANKING.** Implement the ratified [assembly loop ranking](wiki/spec/language/assembly.md#contracts-and-clobbers) and [ranking scope](wiki/spec/language/termination.md#ranking) rule placing `terminates by` on cyclic nested `asm machine` blocks (never on enclosing Omega machine headers).
  - Support `terminates by <register> -> <View>` on nested `asm machine` blocks across parsing, Stage 05 lowering, and Stage 06 backedge descent checking, keeping enclosing ordinary Omega machine headers free of assembly registers.
  - Move `terminates by` onto `asm machine loop` in `checked_asm_rank_decrease`, and add `terminates by` clauses on `asm machine loop` in `checked_asm_countdown` and `checked_asm_zero_branch`.

- **ATOMIC-DOMAIN-RESIDENT.** Implement the ratified `Atomic<T>` domain-qualified resident-value contract in [atomic operations](wiki/spec/language/concurrency.md#atomic-operations) and [data constraints](wiki/spec/language/data_and_literals.md).
  - Parameterize builtin atomics as `Atomic<T>` over admitted hardware atomic scalar carriers (`bool`, `i8`/`i16`/`i32`/`i64`, `u8`/`u16`/`u32`/`u64`, optionally qualified `in D`), keeping `AtomicBool`/`AtomicI8`–`AtomicI64`/`AtomicU8`–`AtomicU64` as unqualified shorthands and rejecting non-hardware widths (`u23`, `u69`) and non-atomic types.
  - Enforce `T`'s domain on zero-initialization, `store`, `swap`, `compare_exchange`, and RMW `fetch_*` (requiring proof that the post-state stays in `T`'s domain for every prior `old: T`), and return `T` with its domain on `load` and prior-value results.
  - Reject `data requires` scalar predicates written directly against atomic cell fields as ill-typed, and rewrite the 38 `atomic_bounded_fetch` and `atomic_bounded_resident` samples onto `Atomic<u32 in AtMost<100>>`.

## Rust compiler release closure

- **WINDOWS-ARM64-TARGET.** The owner ruled on 2026-11-23 that `windows_arm64` (Windows on AArch64, PE/COFF) is the fifth hosted target. Make the compiler produce working Windows ARM64 programs by generalizing the existing AArch64 ([target-aarch64](source-rust/subsystems/compiler/psi-to-native/targets/target-aarch64)) and Windows PE ([image-pe](source-rust/subsystems/compiler/psi-to-native/pipeline/15_objects-to-image/image-pe)) mechanisms, not by copying them. Follow [calling plans](wiki/spec/build/calling_plans.md), [entry roots](wiki/spec/build/entry_roots.md), [provider selection](wiki/spec/build/provider_selection.md#build-owned-target-selection) and [foreign bindings](wiki/spec/build/foreign_bindings.md).
  - Remaining acceptance: on a real `windows_arm64` host, run the native programs and compare termination, stdout and stderr with Psi. Cross-target bytes do not replace this run.

- **RC-RELEASE-RECORD-AND-CLOSURE.** (covers **RC-BUILD-AND-PACKAGES**, **MACOS-X64-HOST-PROFILE**) Close all six [release gates](wiki/drafts/reference/rust_compiler_completion.md#release-matrix) on one revision across `linux_x86_64`, `linux_arm64`, `macos_arm64`, `macos_x86_64`, `windows_x86_64` and `windows_arm64`. Keep lock, closure, target and acceptance isolated per root. Exercise the [public CLI](wiki/spec/build/command_line.md).
  - Establish repository, source semantics, Build and packages, native matrix, diagnostics and representative programs independently. Record expected outputs, intended rejection reasons and matching-host native runs. Include saved-Psi consumption after the producer exits. A gate with missing coverage stays open.
  - Exercise a wrapper that saves the result of `F(@words[0])`, writes `words[1]`, and returns the saved result. The checker must prove the callback’s guarantee for `words[0]`. Change only the write to overwrite `words[0]` with an independent value and require rejection at the wrapper’s postcondition. [Callback result relations](wiki/spec/language/effects.md#callback-result-relations) · [Reproduction in #8272](https://github.com/CathedralOS/Omega/pull/8272)
  - In the unfiltered six-host run, group failures by the first stage that loses the required fact. Check that forwarding a callback result preserves its relation to the same borrowed input and rejects a claim about an independent borrow. Check that taking, refilling and swapping a placed linear field preserves the displaced resources and rejects a second take before refill. If the selected programs omit a positive case or its intended rejection, keep source semantics open and record the missing case.

## Lowered-form checker sectors

- **LOWERED-CHECKER-SECTOR-MAP.** Each item below is a gap in the [lowered-form checker](wiki/drafts/designs/check_on_lowered_form.md) found by running all 8,817 sample projects at `270d993d` on 2026-12-04 (`mbx xtask sample-gate --source-only`, target `linux_x86_64`) with every diagnostic tagged by pipeline stage and refusal kind. 2,027 failed; 1,647 of them stop at the checking stage, where the reader (stage 05) issued 888, the checker proper (stage 06) 452 and shared structural semantics (`psi/semantics`) 277. These items group failures by what the checker does wrong, not by diagnostic text, so most of their samples also appear under a **SAMPLE-SECTOR-** item; work a sample there when one claims it. Delete this item when no item below remains.

- **LOWERED-CHECKER-SECTOR-UNJUDGED.** 863 failing samples are refused with "not supported yet" (kinds `unsupported_construct` and `checker_defect`), which makes no claim about the program: 509 valid programs and 354 invalid twins that stop before their intended error. The reader issues 503, shared semantics 262 and stage 06 94. One site accounts for most of each group, so fix the site and recount:
  - 72 samples at [machine_validation.rs:254](source-rust/subsystems/compiler/psi/semantics/src/structural/structural_qualifications/machine_validation.rs) ("a structural cast needs a proved transfer of this exact content projection") and 26 at line 200 of the same file ("transferring conserved content cannot also introduce it"), both `checker_defect`. These are **SAMPLE-SECTOR-CONTENT-CUSTODY**.
  - 42 at stage 05 `read/typing/types/literals.rs:354` ("anonymous integer literal without an expected type", **SAMPLE-SECTOR-ATOMIC-BOUNDS**); 38 at stage 06 `control_flow/rankings.rs:240` ("termination promise over an unranked cycle", **SAMPLE-SECTOR-TERMINATION**); 28 at stage 05 `read/invocations/calls/targets/targets.rs:89` ("static machine arguments", **SAMPLE-SECTOR-STATIC-MACHINE-ARGUMENTS**); 27 at stage 05 `read/bodies/transitions.rs:590` ("qualified or receiver call"); 27 at `psi/semantics` `storage/borrowed_storage/borrowed_storage.rs:913` ("captured storage address has erased runtime coordinates", **SAMPLE-SECTOR-ERASED-COORDINATES**).
  - Every other reached site fails 19 samples or fewer, mostly one family each (**SAMPLE-SECTOR-SINGLE-FAMILY-A** and **-B**).

- **LOWERED-CHECKER-SECTOR-UNREACHED-REFUSALS.** The reader, the checker and shared semantics hold 2,433 "not supported" refusal sites in non-test code: 2,008 in stage 05 (1,854 in `read/`, mostly `Unserved::<Family>("…")`), 300 in stage 06 (213 in `storage/`) and 120 in `psi/semantics`. No sample reaches 2,316 of them. For each module, either write a valid sample that reaches the construct and make the checker judge it, or delete the site because the construct can no longer arrive there. Start with stage 06 `storage/` (208 unreached) and stage 05 `read/typing/` and `read/invocations/`.

- **LOWERED-CHECKER-SECTOR-APP-PROGRAMS.** Four application projects outside `facts/`, `probes/` and `scientific/` still need work.
  - [print_number](samples/cli/basics/print_number): "cannot prove the value of this cast is in the domain it adds" for a `[u8; N]` cast into `Utf8` (and `Ascii`).
  - [cellular_automaton](samples/cli/simulation/cellular_automaton): "this call has no visible declaration in its source scope" for the record application of `Main` (35 sites), then "contract recursive clause call without decreasing concrete operands" in `cell_is_bit`.
  - [borrowed_partition_support](samples/cli/support/fact_dependencies/borrowed_partition_support): "transferring conserved content cannot also introduce it" (**SAMPLE-SECTOR-CONTENT-CUSTODY**).
  - [Hollow](samples/gui/dungeon_crawler): the gate's report cut its diagnostic off after the unreachable-branch warnings; rerun it with `mbx xtask sample-gate --source-only --filter samples/gui/dungeon_crawler` and read the error.

- **LOWERED-CHECKER-SECTOR-WRONG-OBLIGATION.** 284 intended-invalid programs are refused, but not at the obligation they pin. 213 are twins in families whose valid programs also fail and will move with them. The other 71 are in families whose valid programs pass, so the negative alone reaches the wrong obligation (see **NEGATIVE-TWIN-REASONS**): `rule_violation` 20 (`generic_requirement_statement_call` 9, `recast_parent_restoration` 9), `unproved_call_requirement` 20 (`nominal_reference_cleanup` 8, `nested_result_extent` 6, six single bound-check programs), `unestablished_storage` 12 (`match_projected_product_custody` 9, `borrowed_case_result` 3), `conflicting_loan` 9 (`indexed_storage_address_identity`), `unproved_data_domain` 9 (`predicate_type_formation`), `unproved_crash_coverage` 1 (`nominal_reference_cleanup`).

- **LOWERED-CHECKER-SECTOR-INCOMPLETE-EXIT.** 28 intended-invalid programs end with an exit code other than the refusal code because the checker reports the obligation as incomplete ("not supported yet: cannot prove …") instead of refusing it: 16 in `checked_asm_add_carry` and `checked_asm_flag_snapshot` (9 assembly-block entry requirements, 7 `snapshot ^ N & N == N` or `result & N == N` contracts), 4 exact-arithmetic operations in `narrow_to_narrow_truncation_64to8_mask_bound` and `unsigned_32bit_division_remainder_bound`, and 8 range contracts in the `signed_64bit_bitwise_and_mask_bound`, `signed_8bit_division_remainder_bound`, `unsigned_64bit_bitwise_or_bound` and `runtime_count_index` families. Make the prover decide each goal so that the false one is refused.

- **LOWERED-CHECKER-SECTOR-UNPINNED-KINDS.** No sample produces 15 of the checker's refusal kinds, as a pass or a failure: `callable_formation_no_entry`, `callable_formation_unsupplied_evidence`, `unproved_domain_membership`, `unproved_integer_width_positive`, `unproved_theorem_requirement`, `unproved_conserved_obligation`, `unproved_record_index_compatibility`, `invariant_window_opening`, `exceeded_suspension_ceiling`, `exceeded_blocking_ceiling`, `exceeded_termination_ceiling`, `incomplete_law_proof`, `incomplete_proof`, `optimization_publication_failed` and `unsupported_optimization_pass`. For each kind the specification can produce, add a valid program and its intended-invalid twin under `samples/cli/facts/` that is refused with that kind; delete a kind the language can no longer reach.

## Sample failure sectors

- **SAMPLE-SECTOR-MAP.** Each item below is one sector: a cause, or a few related causes, that fails many sample programs, so one repair can clear all of them. The counts come from the fast source check over all 8,817 sample projects at `0b040607` on 2026-12-03 (`mbx xtask sample-gate --source-only --out build/source.json`, target `linux_x86_64`), where 2,095 failed. Delete this item when no sector item remains.
  - A bullet groups samples by their first compiler diagnostic, with names shown as `…` and numbers as `N`. Most families hold about 18 programs, 9 valid and 9 intended-invalid, and the invalid ones usually fail with the valid ones because the checker refuses before it reaches the intended error.
  - Start a bullet with `mbx xtask sample-gate --source-only --filter samples/cli/facts/<core-or-extended>/<family>` on its largest family, and confirm the cause at your revision before repairing it. A shared diagnostic shows where the programs stop, not that they share one root cause.
  - A sector that says a session claimed it was being worked on 2026-12-04. Delete a bullet when its samples pass the full gate, and recount with `mbx xtask sample-gate --summarize build/source.json`.

- **SAMPLE-SECTOR-ACCEPTED-INVALID.** 15 failing samples. A session claimed this sector (soundness (accepted-invalid)) on 2026-12-04. The compiler accepts intended-invalid programs (the gate reports "expected rejection exit 1, got Some(0)"). Take this first: each one is a program the compiler should refuse.
  - 15 samples: "expected rejection exit N, got Some(N)". Families: `foreign_reference_result` 9, `matched_field_windows` 4, `inline_member_helper` 1, `target_layout_derived_constant` 1.

- **SAMPLE-SECTOR-SINGLE-FAMILY-A.** 262 failing samples. A session claimed this sector (single-family rows 19-32) on 2026-12-04.
  - 19 samples: "not supported yet: contract clause application needs an unconditional pure and total operation". Families: `static_evidence_premise` 18, `denotational_self_requirement` 1.
  - 19 samples: "not supported yet: contract result binding". Families: `outcome_structural_evidence` 19.
  - 19 samples: "not supported yet: declaration a checked specialization has no prepared template contract". Families: `may_write_codec` 19.
  - 19 samples: "not supported yet: declaration holding a call whose name resolves to no declaration". Families: `core_float_representation` 17, `w100` 2.
  - 19 samples: "not supported yet: machine a boundary conformer is callable only through its provider slot; declaration … (Handle { arena_index: N, generation: N }); ". Families: `target_recursive_bound` 18, `selected_provider_ranges` 1.
  - 19 samples: "not supported yet: machine a default requirement has no structural carrier". Families: `view_extent_after_write` 19.
  - 19 samples: "not supported yet: machine declared requirement with external supply or an alias". Families: `open_index_distributivity` 18, `ring_law_trait` 1.
  - 19 samples: "not supported yet: preparing logical claim transport: owned claim transport requires an exact inline path". Families: `recoverable_replacement_window` 19.
  - 19 samples: "not supported yet: record operation argument lost its applied schema". Families: `implementation_region_forwarding` 19.
  - 19 samples: "not supported yet: the checker could not judge this program (reference formation changes its captured referent type". Families: `reference_recast_backing_footprint` 18, `fixed_layout_storage` 1.
  - 18 samples: "… does not satisfy the callback binder of …: its static parameters do not match the binder's". Families: `named_const_callable_family` 18.
  - 18 samples: "applied requirement namespace needs an implementation operand". Families: `representation_agreement` 18.
  - 18 samples: "call may block and requires a … or … acknowledgement". Families: `sealed_requirement_member` 17, `captured_map_result` 1.
  - 18 samples: "not supported yet: a byte result has no admitted predicate source". Families: `saved_byte_predicate` 18.

- **SAMPLE-SECTOR-SINGLE-FAMILY-B.** 225 failing samples. A session claimed this sector (single-family rows 33-45) on 2026-12-04.
  - 18 samples: "not supported yet: call qualified or receiver call". Families: `resource_representation` 18.
  - 18 samples: "not supported yet: expression fixed-array reference whose element differs from its view's". Families: `fixed_region_byte_roundtrip` 18.
  - 18 samples: "not supported yet: parameter mutable binding of a shared reference". Families: `shared_byte_view_rebinding` 18.
  - 18 samples: "the successor would borrow one place as mutable more than once". Families: `disjoint_windows` 18.
  - 18 samples: "this call has no visible declaration in its source scope: an unknown machine name is an error wherever it appears, in a statement that never executes ". Families: `may_write_computed_receiver` 18.
  - 18 samples: "this call is qualified by a data declaration, and data does not own machine declarations: call the machine through the module or package that declares". Families: `may_write_codec_argument` 18.
  - 18 samples: "type argument … has the wrong arity (expected N lifetime and N ordinary arguments, found N and N)". Families: `fixed_layout_byte_roundtrip` 18.
  - 17 samples: "call from … to … has an uncovered Trap crash route; publish a same-cause route whose guard covers this invocation". Families: `match_loan_last_use` 3, `crash_entry_nan_equality` 2, `nested_array_element_projection` 1, `nominal_loan_backing_cleanup` 1, `nominal_reference_cleanup` 1, `reference_arrival_handoff` 1, and 8 more.
  - 17 samples: "exact arithmetic". Families: `data_where_standing` 13, `nested_array_element_projection` 1, `checked_dependency_reuse` 1, `bounded_exact_bareiss_step` 1, `build_member_selection` 1.
  - 17 samples: "not supported yet: call reference descriptor has no complete original loan correspondence". Families: `write_only_indexed_reborrow` 8, `borrowed_case_result` 5, `reference_arrival_handoff` 4.
  - 17 samples: "the carrier does not satisfy admission requirement … of domain … at ([i32; N]): an ineligible carrier application is rejected, not an empty domain whi". Families: `compound_index_guard` 17.
  - 16 samples: "… does not satisfy the callback binder of reflect::visit_runtime_fields: it may crash, and the binder declares …". Families: `typed_reflection` 16.
  - 15 samples: "builtin operator … takes unqualified operands only, but … has type … and no operator … is declared for it; remove the domain with a cast first, such a". Families: `foreign_nested_record_backing` 10, `computed_owned_operands` 1, `corrected_mass_domain` 1, `operator_requires_effects` 1, `plan_bits_compact` 1, `mold_front_vent_analysis` 1.

- **SAMPLE-SECTOR-CONTENT-CUSTODY.** 158 failing samples. A session claimed this sector (content custody) on 2026-12-04.
  - 72 samples: "not supported yet: the checker could not judge this program (invalid declared structural qualifications: a structural cast needs a proved transfer of ". Families: `address_count_partition` 17, `content_interval_adjacency` 17, `finite_family_owned_field` 16, `foreign_retained_shared_borrow` 10, `foreign_nested_record_backing` 8, `foreign_retained_mutable_borrow` 4.
  - 26 samples: "not supported yet: the checker could not judge this program (invalid declared structural qualifications: transferring conserved content cannot also in". Families: `borrowed_content_partition` 16, `independent_content_partition` 9, `fact_dependencies` 1.
  - 18 samples: "not supported yet: an abstract content guarantee needs its applied declaration contract". Families: `generic_content_transfer` 18.
  - 10 samples: "not supported yet: while checking DecomposeStructuralValue: qualified decomposition requires its exact owned content input". Families: `content_reunion` 10.
  - 9 samples: "not supported yet: while checking DecomposeStructuralValue: qualified decomposition requires a partition law for each independent input projection". Families: `independent_content_partition` 9.
  - 5 samples: "this call's declared result-domain set does not equal its expected result-domain set; without an expected result, a call selects the empty set: declar". Families: `content_reunion` 5.
  - 4 samples: "cannot read stored contents through write-only access". Families: `write_only_reference_store` 4.
  - 4 samples: "not supported yet: content ancestry cannot relate the returned qualification to an input". Families: `address_count_partition` 2, `content_interval_adjacency` 2.
  - 3 samples: "this value…s result declares …: a type gains or loses a domain only through a cast that names the domain (…, …), never by where the value is supplied". Families: `content_reunion` 2, `borrowed_content_partition` 1.
  - 2 samples: "cast entry … adds domain …, but the operand's type … already carries …; write … to keep it". Families: `content_reunion` 2.
  - 2 samples: "constant … evaluation: this value's type carries no domain and the parameter it is passed for declares …: a type gains or loses a domain only through ". Families: `finite_family_owned_field` 2.
  - 2 samples: "not supported yet: preparing logical claim transport: arrivals disagree on their exact logical claim frontier". Families: `borrowed_content_partition` 2.
  - 1 samples: "constant … evaluation: Terminal result field …: Terminal result contents: Execution(StructuralArgumentPreparation { stage: \…, detail: \…source-rust/s". Families: `fixed_layout_bit_observation` 1.

- **SAMPLE-SECTOR-BORROW-VIEW-DOMAIN.** 105 failing samples. A session claimed this sector (borrow, view and domain) on 2026-12-04.
  - 37 samples: "a reference to a fixed array is not a slice view; use … to borrow an explicit view of the array". Families: `mutable_slice_element_write_bound` 19, `match_runtime_view_extent` 18.
  - 37 samples: "this explicit borrow adds a reference layer beyond the destination type". Families: `returned_write_destination` 11, `write_only_indexed_reborrow` 11, `recast_parent_restoration` 9, `saved_case_predicate` 4, `write_only_reference_store` 2.
  - 31 samples: "this value's type carries no domain and the parameter it is passed for declares …: a type gains or loses a domain only through a cast that names the d". Families: `w100` 3, `foreign_nested_record_backing` 2, `foreign_retained_shared_borrow` 2, `gene_set_enrichment_audit` 2, `foreign_retained_mutable_borrow` 1, `address_model_package` 1, and 20 more.

- **SAMPLE-SECTOR-REACH-AND-RESULT-DOMAIN.** 82 failing samples. A session claimed this sector (reach ceiling and result-domain) on 2026-12-04.
  - 43 samples: "dependency … exceeds its reach ceiling with service …". Families: `opaque_closed_carrier_exchange` 40, `principal_component_row` 1, `process_exit_binding` 1, `range_only_localization` 1.
  - 39 samples: "this call's declared result-domain set does not equal its expected result-domain set; without an expected result, a call selects the empty set: declar". Families: `foreign_retained_shared_borrow` 9, `foreign_nested_record_backing` 8, `foreign_retained_mutable_borrow` 8, `selected_provider_issuance` 8, `case_store_shapes` 1, `const_extent_node_ordinal` 1, and 4 more.

- **SAMPLE-SECTOR-REQUIRES-CONTRACT.** 14 failing samples. A session claimed this sector (requires-contract by family) on 2026-12-04. The families fail on different unproved facts, so work this one family at a time.
  - 14 samples: "cannot prove requires contract for call ...". Families: `nested_array_element_projection` 8, and 5 more.

- **SAMPLE-SECTOR-BITWISE-DISPATCH-ENTRY.** 40 failing samples. A session claimed this sector (bitwise, dispatch and hosted entry) on 2026-12-04.
  - 10 samples: "not supported yet: cannot prove requires contract for call ...". Families: `signed_64bit_bitwise_and_mask_bound` 2, `unsigned_64bit_bitwise_or_bound` 2, `checked_asm_add_carry` 3, `checked_asm_flag_snapshot` 2, `runtime_count_index` 1. These are intended-invalid twins the checker refuses without a verdict. The bitwise four (`invalid_field`, `invalid_match_join`) read the operand through a record field or a join, where the input counterexample search does not reach, so it cannot show `masked` reaching a value below 40. The asm twins compare flag words (`snapshot ^ 1 & 2261 == 85`), which no rule decides.
  - 9 samples: "not supported yet: completion an empty scalar match". Families: `contract_excluded_case` 9. These are the intended-invalid twins: `extract_int<T>(v: Value<T>) -> T` lists only `Integer` with no `T == i32` in force, and typing owes "match does not cover its subject" for that generic body. They rejected (on a lowering refusal) until #8424 excluded the case from each closed application.
  - 20 samples: "hosted … exposes no arrival parameters, but … declares N visible parameters". Families: `installed_entry_storage` 19, `placed_entry_ram` 1. Hosted `ProgramEntry` stays void under [entry roots](wiki/spec/build/entry_roots.md#entry-shape-and-arrival-bridge): rewrite these 20 programs so `main()` owns the local `Registers` storage and lends `@mutable RegisterStorage in Registers::Placed` to `start`, then remove the unused `--entry-ram` CLI flag.
  - 1 sample: "no … declaration accepts collection … and index …; a qualified index requires an exactly matching parameter or an explicit domain cast". Family: `spectrometer_attribution` 1. Its entry now owns its record and its `system` dependency has its reach; 15 index expressions in `spectrometer/input`, `regions`, `matching` and `output` still index with `i32 in Wrapping`, and `main` owes `terminates?` after that.

- **SAMPLE-SECTOR-TERMINATION.** 72 failing samples. A session claimed this sector (asm and machine termination) on 2026-12-04.
  - 38 samples: "not supported yet: contract termination promise over an unranked cycle". Families: `checked_asm_countdown` 19, `checked_asm_zero_branch` 19.
  - 34 samples: "recursive machine-call cycle has no ordinary termination proof: machine … guarantees termination and reaches the cycle through …; give each machine on". Families: `captured_storage_bounds` 18, `operating_envelope` 2, `descriptor_walk` 1, `framed_payload` 1, `fused_count_residual` 1, `generic_element_amplitude` 1, and 10 more.

- **SAMPLE-SECTOR-MISSING-EXPECTATIONS.** 56 failing samples. A session claimed this sector (missing expectation files) on 2026-12-04. These intended-invalid samples lack a diagnostic expectation, which is a gap in the samples, not in the compiler.
  - 56 samples: "intended-invalid sample requires diagnostic expectations". Families: `provider_contract_endpoint` 18, `indexed_recoverable_replacement_window` 9, `checked_asm_rank_decrease` 9, `selected_provider_issuance` 9, `saved_case_predicate` 8, `borrowed_store_call` 1, and 2 more.

- **SAMPLE-SECTOR-ERASED-COORDINATES.** 52 failing samples. A session claimed this sector (erased fields / captured erased coordinates) on 2026-12-04.
  - 27 samples: "not supported yet: machine captured storage address has erased runtime coordinates". Families: `computed_record_window` 15, `matched_field_windows` 8, `complex_amplitude_window` 1, `float_scan_filter` 1, `micrograph_row_windows` 1, `selected_repeat_filter` 1.
  - 19 samples: "not supported yet: parameter erased reference parameter". Families: `erased_reference_contract` 19.
  - 2 samples: "not supported yet: call executable borrowed-storage closure cannot be reconstructed: captured storage address has erased runtime coordinates for machi". Families: `match_loan_last_use` 2.
  - 2 samples: "not supported yet: type data with an erased field that is not a plain scalar while reading the record application …". Families: `erased_member_proven` 1, `zero_value_membership` 1.
  - 1 samples: "not supported yet: parameter erased parameter of a data type". Families: `erased_array_evidence` 1.
  - 1 samples: "not supported yet: type data with an erased field that is not a plain scalar while reading the record application … while reading the record applicati". Families: `erased_witness` 1.

- **SAMPLE-SECTOR-ATOMIC-BOUNDS.** 38 failing samples. A session claimed this sector (atomic bounds in data requires) on 2026-12-04.
  - 38 samples: "not supported yet: expression anonymous integer literal without an expected type". Families: `atomic_bounded_fetch` 19, `atomic_bounded_resident` 19.

- **SAMPLE-SECTOR-STATIC-MACHINE-ARGUMENTS.** 37 failing samples. A session claimed this sector (static machine arguments) on 2026-12-04.
  - 37 samples: "not supported yet: call static machine arguments". Families: `bounded_activation` 19, `structural_issuer_forwarding` 18.

- **SAMPLE-SECTOR-TYPE-EQUATION-ARMS.** 34 failing samples. A session claimed this sector (type-equation arm pruning) on 2026-12-04.
  - 26 samples: "this value has scalar carrier … but the match's common result type requires …: there is no implicit scalar conversion at a receiving type". Families: `case_type_equation_recovery` 17, `case_dependent_default_domain` 9.
  - 8 samples: "not supported yet: expression cast to a type that is not a scalar". Families: `case_dependent_default_domain` 8.

- **SAMPLE-SECTOR-AARCH64-ASSEMBLY.** 25 failing samples. A session claimed this sector (aarch64 targeting) on 2026-12-04. These programs contain AArch64 checked assembly and were checked for `linux_x86_64`; run them on an ARM64 target before treating them as defects.
  - 25 samples: "the … Build row: reachable machine … contains checked assembly that requires aarch64; the selected target is …". Families: `checked_asm_compare_preserves` 9, `checked_asm_arm_load` 8, `checked_asm_fence_contracts` 8.

- **SAMPLE-SECTOR-GENERIC-DATA.** A session claimed this sector (quotient/opaque generic data) on 2026-12-04. Remaining:
  - A quotient of data with storage cannot select the `MereEquivalence` that [quotient formation](wiki/spec/proofs/quotients.md#set-quotient-foundation) requires, so the lowering reader still accepts plain `Equivalence` there (`validate_executable_congruence`). The `proofs_agree` row is refused by the lowered-form checker: it has no proof of `IsMere(Identity::<D>(a, b))` for a record with storage ("mere-proposition obligation is not established"), because the law prover's Hedberg rule (`is_mere` in stage 06 `proofs/laws/proving.rs`) covers plain inductive data only. [Admitting a rule](wiki/spec/proofs/foundation.md#admitting-an-arithmetic-rule) asks for a theorem the mathematical core checks, not a trusted certificate rule. Once the row proves, require `MereEquivalence` in the reader and move `quotient_closed_literal`, `quotient_runtime_carrier` and the quotient fixtures to it.
  - A generic quotient of data with storage is refused ("type generic quotient of data with storage"). Its laws need a generic implementation such as `Related<T [copy]> satisfies Equivalence<Carrier<T>, related<T>>`, which `generic_conformance_witnesses` refuses on its own ("static implementation family needs its general binder or region proof"): `can_check_implementation_parameter` admits neither a binder with a property bound nor a trait's relation parameter. After that, the law rows need a nested type selection for `Identity::<Carrier<T>>` and each closed application must find its owning conformance row.
  - `Identity` over a record literal is refused ("Identity operand has no term at its written carrier").
  - `opaque_closed_carrier_exchange`: the 40 independent-composition programs wait on the owner question about naming a dependency's own service in its reach ceiling.

- **SAMPLE-SECTOR-PROPOSITIONS.** 6 failing samples. A session claimed this sector (propositions / dynamic selection) on 2026-12-04.
  - 3 samples: "not supported yet: contract dynamic selection used as a static structural subject". Families: `partitioned_match_records` 1, `partitioned_scan_output` 1, `reborrowed_partition_output` 1.
  - 3 samples: "not supported yet: declaration proposition". Families: `named_proposition_roster` 1, `plural_named_witnesses` 1, `proposition_surface` 1.

- **SAMPLE-SECTOR-UNCLAIMED.** 727 failing samples that no session has claimed. When you take a bullet, move it into its own sector item.
  - 18 samples: "storage is changed while a conflicting reference remains live (conflicting loans)". Families: `match_loan_last_use` 14, `reference_arrival_handoff` 2, `case_match_payload_loan` 1, `stamped_message_dispatch` 1.
  - 21 samples: "machine … has an uncovered Trap crash; publish a same-cause … route whose guard covers this site". Families: `build_target_provider` 9, `disk_collision_lab` 5, `returned_write_destination` 4, `mold_front_vent_analysis` 2, `inferred_record_equation_call` 1.
  - 20 samples: "root grant subject … must name one visible provider or admitted machine declaration". Families: `progress_selector` 9, `selected_value_application` 8, `write_only_reference_store` 1, `sealed_requirement_member` 1, `selected_crash_formal` 1.
  - 19 samples: "cannot prove requires clause N of the called machine". Families: `ieee_guard_i32_from_f64` 11, `stored_exclusive_byte_view` 1, `stored_shared_byte_view_element_lend` 1, `signed_64bit_shift_right_arithmetic_bound` 1, `signed_64bit_wrapping_subtraction_bound` 1, `signed_8bit_exact_subtraction_bound` 1, and 3 more.
  - 15 samples: "storage is observed outside its live exclusive reference (conflicting loans)". Families: `indexed_storage_address_identity` 9, `match_computed_root` 4, `selected_window_replacement` 1, `spatial_sensor_deployment` 1.
  - 14 samples: "not supported yet: termination promise invokes a callable without a termination guarantee: machine … guarantees termination but calls a boundary servi". Families: `alarm_probe` 1, `alarm_probe2` 1, `array_index_from_call` 1, `direction_command` 1, `dual_accumulator_recursion` 1, `multi_value_calls` 1, and 8 more.
  - 13 samples: "no … declaration accepts collection … and index …; a qualified index requires an exactly matching parameter or an explicit domain cast". Families: `div_result_loop` 1, `bounded_sequence_alignment` 1, `crossover_experiment_design` 1, `ecological_rarefaction` 1, `invalid_regularized_deconvolution` 1, `layered_toolpath_coverage` 1, and 7 more.
  - 13 samples: "this value…s result declares …: a type gains or loses a domain only through a cast that names the domain (…, …), never by where the value is supplied". Families: `non_owning_reference_erasure` 10, `error_correcting_telemetry` 1, `research_record_linkage` 1, `trophic_energy_reconciliation` 1.
  - 13 samples: "unestablished storage: owned storage is used after its value was transferred or consumed". Families: `match_projected_product_custody` 9, `borrowed_case_result` 3, `nested_machine_invocation` 1.
  - 12 samples: "not supported yet: call a writable provider borrow needs its exact payload region". Families: `foreign_reference_result` 9, `computed_record_window` 2, `matched_field_windows` 1.
  - 12 samples: "not supported yet: call argument that names storage another argument lends". Families: `descriptor_replacement_order` 9, `float_first_case_zero` 1, `stage_vector_match` 1, `layered_particle_settling` 1.
  - 9 samples: "<path> … is not a type property: Omega has no data property or generic bound for suspension, CPU affinity, host-thread affinity or address stability". Families: `suspension_transported_loan` 9.
  - 11 samples: "the evaluated call operand is not a runtime callable". Families: `phase_change_calorimetry` 2, `conservative_advection` 1, `d_optimal_calibration_design` 1, `laboratory_protocol` 1, `metabolic_flux_analysis` 1, `microphone_delay_beamforming` 1, and 4 more.
  - 10 samples: "… has no field … for this pattern to name". Families: `foreign_nested_record_backing` 9, `foreign_retained_shared_borrow` 1.
  - 10 samples: "boundary requirement … has no provider on target …: the Build selects none and the target package declares no default". Families: `foreign_indirect_float_record_result` 10.
  - 10 samples: "not supported yet: boundary call needs its structural qualification proof". Families: `opaque_closed_carrier_exchange` 9, `linear_routed_label` 1.
  - 10 samples: "not supported yet: cannot prove the entry requirement of assembly block … from the incoming register state". Families: `checked_asm_add_carry` 5, `checked_asm_flag_snapshot` 5.
  - 10 samples: "not supported yet: machine generic machine read without arguments: …". Families: `indexed_recoverable_replacement_window` 9, `selector_once` 1.
  - 10 samples: "runtime value … cannot be bound to … in a static-only application". Families: `selected_value_application` 8, `runtime_count_index` 2.
  - 10 samples: "target … has no unique checked entry contract". Families: `ieee_guard_i32_from_f64` 6, `linear_ack_arms` 1, `exact_contingency_inference` 1, `layered_particle_settling` 1, `voice_period_tracking` 1.
  - 10 samples: "this value has scalar carrier … but the machine's result requires …: there is no implicit scalar conversion at a receiving type". Families: `nested_machine_invocation` 9, `w100` 1.
  - 10 samples: "this value has scalar carrier … but the parameter it is passed for requires …: there is no implicit scalar conversion at a receiving type". Families: `generic_requirement_statement_call` 9, `gene_set_enrichment_audit` 1.
  - 9 samples: "cannot prove the value of this cast is in the domain it adds". Families: `fixed_layout_bit_observation` 8, `print_number` 1.
  - 9 samples: "not supported yet: admitted source selection Operator remains unresolved as CheckedOperator in … at attributes.name.words[N]; operator completion: exp". Families: `nested_borrow_qualification` 9.
  - 9 samples: "not supported yet: admitted source selection Operator remains unresolved as CheckedOperator in … at cells[__hoist_0].storage[N]; operator completion: ". Families: `borrowed_result_field_domains` 9.
  - 9 samples: "not supported yet: call qualified or receiver call; the check". Families: `representation_conversion` 9.
  - 9 samples: "not supported yet: contract index of something that is not storage". Families: `open_array_const_implementation` 9.
  - 9 samples: "not supported yet: declaration a selected static callback exceeds its authored reach bound". Families: `static_callback_reach` 9.
  - 9 samples: "not supported yet: typing array literal element". Families: `scalar_array_row_construction` 9.
  - 9 samples: "not supported yet: typing case of another type than its subject's". Families: `generic_case_subject` 9.
  - 9 samples: "this expression has no visible value declaration in its source scope: an unknown name is an error wherever it appears". Families: `checked_asm_rank_decrease` 9.
  - 9 samples: "this value's type carries no domain and the place it is assigned to declares …: a type gains or loses a domain only through a cast that names the doma". Families: `nominal_loan_backing_cleanup` 2, `data_where_standing` 1, `dimensional_stack_audit` 1, `finite_horizon_controller` 1, `landcover_area_resampling` 1, `rail_limited_amplifier` 1, and 2 more.
  - 8 samples: "call … has no observation-free, reach-free, crash-free value denotation". Families: `provider_contract_endpoint` 8.
  - 8 samples: "cannot prove requires clause N of a data type". Families: `data_where_standing` 4, `coupled_requires_construction` 1, `integer_multiple_remainder` 1, `field_order_cycle` 1, `site_service_regions` 1.
  - 8 samples: "not supported yet: admitted source selection Operator remains unresolved as CheckedOperator in … at cell.storage[N]; operator completion: expected (Ha". Families: `borrowed_result_field_domains` 8.
  - 8 samples: "not supported yet: contract clause application has no record in scope". Families: `provider_contract_endpoint` 8.
  - 8 samples: "not supported yet: contract termination under a progress premise". Families: `progress_selector` 8.
  - 8 samples: "not supported yet: machine a named default has no complete storage predicate theory". Families: `foreign_retained_shared_borrow` 8.
  - 8 samples: "source declaration-selection admission: selected local binding is outside its actual lexical context; lexical owner (\…, Handle { arena_index: N, gene". Families: `runtime_count_index` 8.
  - 8 samples: "this value's type carries no domain and the local it initializes declares …: a type gains or loses a domain only through a cast that names the domain ". Families: `opaque_closed_carrier_exchange` 2, `selected_provider_issuance` 2, `derived_content_partition` 2, `ascii_indexed_write` 1, `borrowed_ascii_array_param` 1.
  - 9 samples: "native syscall binding for … requires a calling policy with target SupervisorCall entry control". Families: `nominal_loan_backing_cleanup` 8, `progress_provider` 1.
  - 7 samples: "no direct product dependency named … supplies …". Families: `recorded_build_role` 7.
  - 7 samples: "not supported yet: expression storage view differs from its retained reference type". Families: `non_owning_reference_erasure` 7.
  - 7 samples: "this value's type carries no domain and the field it initializes declares …: a type gains or loses a domain only through a cast that names the domain ". Families: `foreign_nested_record_backing` 2, `foreign_retained_shared_borrow` 2, `foreign_retained_mutable_borrow` 1, `indexed_account_post` 1, `transmission_line_reflections` 1.
  - 6 samples: "cannot prove ensures contract for exit ...". Families: `target_layout_derived_constant` 2, `operand_schedule` 1, `profile_slot_index` 1, `quantizer_reconstruction_bound` 1, `sibling_dep_queries` 1.
  - 6 samples: "cannot prove subslice range". Families: `nested_result_extent` 6.
  - 6 samples: "not supported yet: a borrowed window has no exact live backing correspondence". Families: `match_effectful_subject_custody` 6.
  - 6 samples: "not supported yet: call reference descriptor has no authenticated formation or incoming loan". Families: `case_match_payload_loan` 6.
  - 6 samples: "not supported yet: cleanup reference write has no actual owner-prestate backing". Families: `match_effectful_subject_custody` 6.
  - 6 samples: "not supported yet: the checker could not judge this program (component cleanup exceeds its supplied action bound". Families: `match_effectful_subject_custody` 6.
  - 225 samples across 139 further diagnostics, fewer than six samples each, mostly single programs under `samples/cli/probes/` and `samples/cli/scientific/`. List them with the summarize command in **SAMPLE-SECTOR-MAP**.
